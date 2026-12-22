import argparse
import json
import subprocess
import sys
from pathlib import Path

from create_loc_tables import render_table, write_to_file
from parse_bi_transaction_traces import (
    analyze_bi_output,
    parse_bi_output,
    summarize_bi_output,
)

REPO_ROOT = Path(__file__).parent.parent.resolve()

# On the Ethernet waveforms, we have 30 ns per clock cycle
# On the other waveforms, we have 20,000,000,000 ns per clock cycle
BENCHMARKS = [
    ("ethmac", "Ethernet", 30),
    ("reader_control", "Reader Control", 20_000_000_000),
    ("reader_data", "Reader Data", 20_000_000_000),
    ("writer_control", "Writer Control", 20_000_000_000),
    ("writer_data", "Writer Data", 20_000_000_000),
]


def format_runtime(seconds: float) -> str:
    if seconds >= 60:
        return f"{seconds / 60:.1f}min"
    else:
        return f"{seconds:.2f}s"


def load_timing_measurements(path: Path) -> dict[str, float]:
    """Load reconstructor execution time measurements from an input filepath"""
    if not path.is_file():
        sys.exit(f"Failed to find Hyperfine results at {path}")
    timings = {}
    for result in json.loads(path.read_text())["results"]:
        if any(code != 0 for code in result["exit_codes"]):
            sys.exit(f"The reconstructor failed while timing {result['command']}")
        timings[result["command"]] = result["mean"]
    return timings


def create_benchmark_column(
    bench_dir: Path, name: str, ns_per_cycle: int, mean: float
) -> list[str]:
    """Creates the values for a column in Table 2 (where each column corresponds to a different Wishbone benchmark)"""
    log = bench_dir / f"{name}.log"
    trace = parse_bi_output(log)
    if not trace:
        sys.exit(f"Found no transactions in {log}, see {bench_dir / name}.err.log")
    summary = summarize_bi_output(analyze_bi_output(trace, ns_per_cycle))

    transactions = summary["No. of non_trivial transactions"]
    busy_cycles = summary["Total no. of non_trivial cycles"]
    idle_cycles = summary["Total no. of idle cycles"]
    total_cycles = busy_cycles + idle_cycles + summary["Total no. of reset cycles"]

    return [
        format_runtime(mean),
        f"{total_cycles:,.0f}",
        f"{transactions:,}",
        f"{idle_cycles / total_cycles:.0%}",
        f"{busy_cycles / transactions:.2f}",
    ]


def main():
    parser = argparse.ArgumentParser(
        description="Reproduces the reconstructor benchmark table (Table 2) in the Paso paper"
    )
    parser.add_argument(
        "--working-dir", help="Output directory in which to save results", required=True
    )
    parser.add_argument(
        "--skip-bench",
        action="store_true",
        help="Reuse the benchmark results already in the working directory",
    )
    args = parser.parse_args()

    working_dir = Path(args.working_dir).resolve()
    bench_dir = working_dir / "bi_bench_output"
    working_dir.mkdir(parents=True, exist_ok=True)

    # First run bench_bi.sh to collect timing measurements across 10 runs on each Wishbone benchmark
    if not args.skip_bench:
        subprocess.run(["cargo", "build", "--release"], cwd=REPO_ROOT, check=True)
        (bench_dir / "timings.json").unlink(missing_ok=True)
        subprocess.run(
            ["./artifact_evaluation_scripts/bench_bi.sh", str(bench_dir)],
            cwd=REPO_ROOT,
            check=True,
        )

    # Then, compute the mean reconstructor runtime
    timings = load_timing_measurements(bench_dir / "timings.json")
    columns = [
        [
            "Benchmark",
            "Mean Runtime",
            "Total Cycles",
            "WB Transactions",
            "Idle Cycles",
            "Mean Tx. Length",
        ]
    ]
    for benchmark_name, column_label, ns_per_cycle in BENCHMARKS:
        if benchmark_name not in timings:
            sys.exit(f"Missing timing result for {benchmark_name}")
        columns.append(
            [column_label]
            + create_benchmark_column(
                bench_dir, benchmark_name, ns_per_cycle, timings[benchmark_name]
            )
        )

    # Render table
    table = render_table([list(row) for row in zip(*columns)])
    write_to_file(working_dir / "table2.txt", table)
    print(table)
    print(f"Wrote table to {working_dir / 'table2.txt'}")


if __name__ == "__main__":
    main()
