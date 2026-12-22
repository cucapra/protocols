import csv
import glob
import os
import sys
from typing import Any

import numpy as np

"""
Computes the min/max/mean wall-clock time from the CSVs containing the wall-clock time measurements
for the BI on long waveforms on Gorgonzola.
"""

# Replace output directory as appropriate
DEST_DIR = "artifact_evaluation_scripts/timing_data"
TIMING_RUNS_DIR = "artifact_evaluation_scripts/timing_runs"


# Different configurations of the long Wishbone waveforms
def wb_series(tb):
    return {
        f"{port}_{version}": f"{TIMING_RUNS_DIR}/wb_{tb}_{dut}_{version}_run*_100.csv"
        for port, dut in (("data", "WishboneData"), ("control", "WishboneControl"))
        for version in ("full", "reduced")
    }


# Data for each of the panels in Matplotlib (where each panel is a line plot)
PANELS: list[dict[str, Any]] = [
    {
        "name": "ethmac",
        "series": {
            a: f"{TIMING_RUNS_DIR}/ethmac_{a}_run*.csv" for a in ("full", "reduced")
        },
        "dest": f"{DEST_DIR}/ethmac_timing_aggregate_data.csv",
        "stride": 20,  # Only plot every 20 rows (as the CSV is too large)
        "divisor": 1e6,
        "x_column": "cycles_millions",
        "ratios": [("full", "reduced")],
    },
    {
        "name": "wb_reader",
        "series": wb_series("reader"),
        "dest": f"{DEST_DIR}/wb_reader_timing_aggregate_data.csv",
        "stride": 1,
        "divisor": 1e3,
        "x_column": "cycles_thousands",
        "ratios": [("data_full", "data_reduced"), ("control_full", "control_reduced")],
    },
    {
        "name": "wb_writer",
        "series": wb_series("writer"),
        "dest": f"{DEST_DIR}/wb_writer_timing_aggregate_data.csv",
        "stride": 1,
        "divisor": 1e3,
        "x_column": "cycles_thousands",
        "ratios": [("data_full", "data_reduced"), ("control_full", "control_reduced")],
    },
]


def load_series(pattern):
    """Loads the two columns (no. of clock cycles & elapsed wall-clock time) from a CSV specified by the input filepath"""
    paths = sorted(glob.glob(pattern))
    if not paths:
        return None, None
    runs = []
    for path in paths:
        with open(path) as f:
            rows = [(int(a), int(b)) for a, b in list(csv.reader(f))[1:]]
        runs.append(rows)
    steps = np.array([r[0] for r in runs[0]])
    for path, rows in zip(paths, runs):
        if not np.array_equal(np.array([r[0] for r in rows]), steps):
            sys.exit(f"steps differ across runs: {path}")
    return steps, np.array([[r[1] / 1e6 for r in rows] for rows in runs])


def summarize(data):
    """Computes summary statistics (mean/min/max) about the wall-clock time of the BI on long waveforms"""
    steps = None
    samples = {}
    for name, pattern in data["series"].items():
        s, runs = load_series(pattern)
        if s is None or runs is None:
            return None
        if steps is None:
            steps = s
        elif not np.array_equal(steps, s):
            sys.exit(f"steps differ between series for {data['name']}")
        samples[name] = runs

    if steps is None:
        return None

    stride = data["stride"]
    keep = np.arange(0, len(steps), stride)
    if keep[-1] != len(steps) - 1:
        keep = np.append(keep, len(steps) - 1)

    columns = {}
    for name in data["series"]:
        selected = samples[name][:, keep]
        columns[f"{name}_mean"] = selected.mean(axis=0)
        columns[f"{name}_min"] = selected.min(axis=0)
        columns[f"{name}_max"] = selected.max(axis=0)

    with open(data["dest"], "w", newline="") as f:
        w = csv.writer(f)
        w.writerow([data["x_column"]] + list(columns))
        for j, i in enumerate(keep):
            w.writerow(
                [f"{steps[i] / data['divisor']:.4f}"]
                + [f"{c[j]:.4f}" for c in columns.values()]
            )

    return len(keep), {n: samples[n].shape[0] for n in samples}, columns


def main():
    os.makedirs(DEST_DIR, exist_ok=True)
    for panel in PANELS:
        result = summarize(panel)
        if result is None:
            print(f"{panel['name']}: no run files found, skipped")
            continue
        n_rows, n_runs, columns = result
        runs = sorted(set(n_runs.values()))
        runs_desc = str(runs[0]) if len(runs) == 1 else f"{runs} (uneven)"
        print(
            f"{panel['name']}: {runs_desc} runs per series, {n_rows} rows -> {panel['dest']}"
        )
        for name in panel["series"]:
            mean = columns[f"{name}_mean"][-1]
            lo = columns[f"{name}_min"][-1]
            hi = columns[f"{name}_max"][-1]
            print(f"    {name:16} mean {mean:8.3f}s  min-max [{lo:.3f}, {hi:.3f}]")
        for a, b in panel["ratios"]:
            print(
                f"    {a} / {b}: {columns[f'{a}_mean'][-1] / columns[f'{b}_mean'][-1]:.2f}x"
            )


if __name__ == "__main__":
    main()
