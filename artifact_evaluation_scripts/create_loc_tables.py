import argparse
import json
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

"""
This script reproduces the two tables from the paper containing lines of code (LoC) measurements (Tables 1 and 3)
for Paso protocols: it uses `cloc` to count the LoC in the appropriate Paso protocols, then saves the tables as txt 
files in the directory specified via the required `--working-dir` CLI argument.
"""

REPO_ROOT = Path(__file__).parent.parent.resolve()

# Regex for the `struct/interface` keywords (structs/interfaces not considered when computing LoC for Paso protocols)
STRUCT_INTERFACE_DEFINITIONS = re.compile(r"^\s*(struct|interface)\b")

# Regex for the `prot` keyword, along with the name of the protocol
PROT_DEFINITION = re.compile(r"^\s*prot\s+\w+")


# A row in table 1 / table 3
@dataclass
class TableRow:
    # The name of the DUT
    dut_name: str

    # Filepaths to relevant `.prot` files
    protocol_files: list[str]


table1_rows = [
    TableRow(
        "AES-128 Encryption Core",
        [
            "examples/tinyaes128/aes128_expand_key.prot",
            "examples/tinyaes128/aes128_round.prot",
            "examples/tinyaes128/aes128.prot",
        ],
    ),
    TableRow("APB Manager", ["examples/apb/apb.prot"]),
    TableRow("APB SRAM Subordinate", ["examples/apb/apb.prot"]),
    TableRow("AXI-Stream Adapter", ["tests/fpga-debugging/axis-adapter-s3/s3.prot"]),
    TableRow(
        "AXI-Stream Frame FIFO",
        ["examples/axis-frame-fifo/axis_fifo.prot"],
    ),
    TableRow("AXI-Stream Manager", ["tests/fpga-debugging/axi-stream-s2/s2.prot"]),
    TableRow("BaseJump STL FIFO", ["tests/fifo/fifo.prot"]),
    TableRow("Multiplier (PicoRV32 RISC-V Core)", ["examples/picorv32/pcpi_mul.prot"]),
    TableRow(
        "Register file (Engine-V RISC-V Core)",
        ["examples/enginev/enginev_regfile.prot"],
    ),
    TableRow("Register file (SERV RISC-V Core)", ["examples/serv/serv_regfile.prot"]),
    TableRow("Wishbone SRAM", ["examples/wishbone/wishbone.prot"]),
    TableRow("Wishbone FIFO", ["examples/wishbone/wishbone.prot"]),
]

table3_rows = [
    TableRow(
        "axi-lite-s1",
        [
            "tests/fpga-debugging/axi-lite-s1/s1_write.prot",
            "tests/fpga-debugging/axi-lite-s1/s1_read.prot",
        ],
    ),
    TableRow("axi-stream-s2", ["tests/fpga-debugging/axi-stream-s2/s2.prot"]),
    TableRow("axis-adapter-s3", ["tests/fpga-debugging/axis-adapter-s3/s3.prot"]),
    TableRow("axi-burst-s4", ["tests/fpga-debugging/axi-burst-s4/s4_fixed.prot"]),
    TableRow("axis-async-fifo-c4", ["tests/fpga-debugging/axis-async-fifo-c4/c4.prot"]),
]


def parse_args() -> Path:
    """Parses CLI args, returning the filepath for the output directory in which to store the txt files containing the tables."""
    parser = argparse.ArgumentParser(
        description="Reproduces the tables containing lines of core measurements (Tables 1 and 3) in the Paso paper"
    )
    parser.add_argument("--working-dir", help="Output directory", required=True)
    args = parser.parse_args()

    working_dir = Path(args.working_dir)

    # Ensure that all the filepaths specified in `` actually exist
    for table_row in table1_rows + table3_rows:
        for protocol_filepath in table_row.protocol_files:
            protocol_file = REPO_ROOT / protocol_filepath
            if not protocol_file.is_file():
                sys.exit(f"Failed to find {table_row.dut_name} at {protocol_file}")

    return working_dir


def remove_struct_definitions(file_contents: str) -> str:
    """Removes struct/interface definitions from the contents of a `.prot` file"""
    lines_retained = []
    inside_struct = False
    for line in file_contents.splitlines():
        if not inside_struct and STRUCT_INTERFACE_DEFINITIONS.match(line):
            inside_struct = True
        if inside_struct:
            if "}" in line:
                inside_struct = False
            continue
        lines_retained.append(line)
    return "\n".join(lines_retained) + "\n"


def count_prots(file_contents: str) -> int:
    """Counts the no. of protocol definitions inside a `.prot` file"""
    return len(
        [line for line in file_contents.splitlines() if PROT_DEFINITION.match(line)]
    )


def count_loc(protocols: list[str]) -> int:
    """Uses `cloc` to count the LoC for a protocol definition"""

    cloc = shutil.which("cloc")
    if cloc is None:
        sys.exit(
            "Failed to find cloc (needed to count LoC). Please install cloc first."
        )

    with tempfile.TemporaryDirectory() as tmp:
        for idx, protocol in enumerate(protocols):
            source = (REPO_ROOT / protocol).read_text()
            (Path(tmp) / f"{idx}.prot").write_text(remove_struct_definitions(source))
        result = subprocess.run(
            [
                cloc,
                "--force-lang=Rust,prot",
                "--skip-uniqueness",
                "--json",
                "--quiet",
                tmp,
            ],
            check=True,
            capture_output=True,
            text=True,
        )
    return json.loads(result.stdout)["SUM"]["code"]


def create_loc_table(header_row: list[str], rows: list[TableRow]) -> list[list[str]]:
    """Creates a table containing LoC measurements & the no. of protocol definitions"""
    output = [header_row]
    for row in rows:
        loc = count_loc(row.protocol_files)
        num_protocol_definitions = sum(
            count_prots((REPO_ROOT / protocol).read_text())
            for protocol in row.protocol_files
        )
        output.append([row.dut_name, str(loc), str(num_protocol_definitions)])
    return output


def render_row_in_table(column_width: list[int], row: list[str]) -> str:
    """Renders a row in the table as plaintext"""
    cells = [cell.ljust(width, " ") for cell, width in zip(row, column_width)]
    return "   ".join(cells).rstrip()


def render_table(table: list[list[str]]) -> str:
    """Renders a table as a plaintext string. Precondition: the first element of `table` is the header for the table."""
    if len(table) == 0:
        return ""

    # Determine the width of each column in the rendered table
    num_columns = len(table[0])
    column_widths = [0] * num_columns
    for row in table:
        assert len(row) == num_columns, (
            f"Expected all rows to have {num_columns} columns, but this row has {len(row)}:\n{row}"
        )
        for idx, cell_value in enumerate(row):
            column_widths[idx] = max(column_widths[idx], len(cell_value))

    output = []
    body = table

    # Render the table header
    output.append(render_row_in_table(column_widths, table[0]))
    output.append("-" * len(output[0]))

    # Render the body of the table
    body = table[1:]
    output += [render_row_in_table(column_widths, row) for row in body]

    return "\n".join(output) + "\n"


def write_to_file(filename: Path, content: str):
    """Writes `contents` to the file at `filename`"""
    with open(filename, "w") as opened_file:
        opened_file.write(content)


def main():
    working_dir = parse_args()

    if not working_dir.exists():
        working_dir.mkdir(parents=True)

    table1 = create_loc_table(["DUT Description", "LoC", "# prot"], table1_rows)
    write_to_file(working_dir / "table1_loc.txt", render_table(table1))

    table3 = create_loc_table(
        ["Bug ID from Ma et al.", "LoC", "No. of prot"], table3_rows
    )
    write_to_file(working_dir / "table3_loc.txt", render_table(table3))

    print(f"Wrote to .txt files in the directory `{working_dir}`")


if __name__ == "__main__":
    main()
