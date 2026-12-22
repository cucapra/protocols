# Paso: Specifying RTL Communication as Programs 

This repository contains the artifact for our ASPLOS 2027 paper. The artifact includes:
- The Rust implementation of the Paso language, along with the interpreter and reconstructor tools described in the paper
- Waveform (signal trace) files correpsonding to fixed/buggy AXI-Stream Verilog implementations, obtained from the [artifact for "Debugging in the Brave New World of Reconfigurable Hardware" (Ma et al. ASPLOS 2022)](https://github.com/efeslab/hardware-bugbase/tree/7702e478f4ffdca477273d5a395992ecf006d70f)
- Waveform files corresponding to open-source Wishbone implementations on GitHub 
- Benchmarking scripts in Bash and Python

## Kick the Tyres
To quickly test that the artifact works on your machine, we recommend going through the following steps:
- [Installation](#installation)
- [Obtaining Waveform Files](#obtaining-waveform-files)
**TODO**


## Installation

We provide two ways to install all dependencies required for this artifact. 
Feel free to pick your preferred installation method and navigate to the appropriate section of the instructions:
- Automatic installation using a provided shell script ([Automatic Installation](#automatic-installation))
- [Manual installation](#manual-installation-est-30-50-min)

We have tested this artifact with the following versions of these dependencies:
- Rust 1.97.0
- Python 3.12
- uv 0.11.21
- Yosys 0.66
- Just 1.55.1
- Runt 0.4.1

### Automatic Installation 
To automatically install all required dependencies, run the [`./install.sh`](./install.sh) Bash script from the root of this repository 
(we have tested this script on macOS and Linux). This script also creates a Python virtual environment using `uv`. 

### Manual Installation (Est. 30-50 min)
Note: the instructions below assume a macOS environment with the Homebrew package manager installed. 
On other operating systems, please install these dependencies using an appropriate package manager (e.g., `apt-get` for Linux).


1. **Package manager**: Ensure you have [Homebrew](https://brew.sh) (for macOS) or apt-get (for Linux) installed. 

(If not, on macOS, follow [these instructions](https://docs.brew.sh/Installation) to install Homebrew.)

2. **Rust**: Install a recent version of Rust using the [rustup](https://rustup.rs) installer. 
This involves running the following command, then following the on-screen instructions:

```sh
$ curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
```

(This command installs the Rust compiler `rustc` and the `cargo` build system.)

If you already have Rust installed locally on your machine, please make sure it is up to date: 
when in doubt, run `rustup update` to update your version of Rust to the latest. 

3. **Python & uv**: 

Install the Python package manager [`uv`](https://docs.astral.sh/uv/) by following the instructions [here](https://docs.astral.sh/uv/getting-started/installation/#installation-methods). 
On macOS and Linux, this involves running the following:
```bash
$ curl -LsSf https://astral.sh/uv/install.sh | sh
```

Then, from the root of this repository, run `uv sync` to create a Python virtual environment with the appropriate Python version (3.12)
and install all Python dependencies:

```bash
$ uv sync
```

4. **Other dependencies**: Run the following (replace `brew` with another package manager if not on macOS):

```sh
$ brew install hyperfine just yosys 
```

This command installs: 
- [Hyperfine](https://github.com/sharkdp/hyperfine), a command-line benchmarking tool
- [Just](https://github.com/casey/just), a command runner
- [Yosys](https://yosyshq.readthedocs.io/projects/yosys/en/latest/)

5. **Runt**: Run the following command to install our fork of [Runt](https://github.com/rachitnigam/runt), a command-line tool we use for snapshot tests:

```sh
$ cargo install --git https://github.com/Nikil-Shyamsunder/runt.git
```

Runt compares the output of our tools to expected outputs stored in dedicated `.expect` files. 


## Obtaining Waveform Files

To obtain the waveform files required for the artifact, first install Git LFS, then `pull` using `git lfs`. 
Instructions for doing so are as follows:

```sh
$ brew install git-lfs
$ git lfs install
$ git lfs pull  # This downloads the actual waveform files
```

## Artifact Setup
- Run `cargo build --release` to compile the Rust code with compiler optimizations enabled
- Run `just test` to execute all unit tests (`cargo test`) + snapshot tests (via Runt)
- To generate HTML documentation, run `just doc` (this opens Cargo-generated docs in your browser)

## Reconstructor CLI
The CLI for the reconstructor can be used as follows:
```bash 
$ cargo reconstruct --help
analyze signal traces to extract transactions

Usage: reconstruct [OPTIONS] --wave <WAVE_FILE>

Options:
  -p, --protocol <PROTOCOLS_FILE>
          One or several protocol files.
  -w, --wave <WAVE_FILE>
          Path to a waveform trace (.fst, .vcd, .ghw) file
  -i, --instances <INSTANCES>...
          A mapping of DUT struct in the protocol file to an instance in the signal trace. Can be used multiple times. Format is: `${instance_name}:${dut_struct_name}
  -v, --verbose...
          Increase logging verbosity
  -q, --quiet...
          Decrease logging verbosity
      --sample-posedge <SIGNAL_TO_SAMPLE_ON_RISING_EDGE>
          Optional argument which specifies the name of the signal to sample on a rising edge (posedge). If enabled, this flag acts as the "clock" signal for the monitor. Note: the full path to the signal should be passed as this argument, e.g. `uut_rx.clk`, where `uut_rx` is an instance in the signal trace
      --include-idle
          Optional flag: if enabled, always prints out idle transcations regardless of whether the protocol has been annotated with `#[idle]`
      --show-steps
          If enabled, displays the start & end step for each inferred transaction
      --include-in-progress
          This flag will make the reconstructor append any in-progress transactions to the trace
      --show-waveform-time

      --time-unit <TIME_UNIT>

      --max-traces <MAX_TRACES>
          Limit the number of traces written to stdout
      --color <COLOR_CHOICE>
          To suppress colors in error messages, pass in `--color never`. Otherwise, by default, error messages are displayed with colors [default: auto] [possible values: auto, always, never]
  -d, --display-hex
          If enabled, displays integer literals using hexadecimal notation
      --force-x-to-zero
          Instead of randomizing x/z signals, just use zero
      --allow-branch-on-arg
          Allow arguments to appear in while/if conditions
      --status-only
          Print only Pass or Fail instead of inferred transactions and diagnostics
      --print-time-every-n-cycles <N>
          Sample the wall-clock time every N steps (clock cycles) and print all the `step,elapsed_us` measurements to stderr once the reconstructor finishes
  -h, --help
          Print help
```

Example usage:
```bash
$ cd tests
$ cargo reconstruct -p adders/add_d1.prot --wave adders/add_d1.fst --instances add_d1:Adder
```

## Interpreter CLI
The interpreter has a CLI, which can be invoked as follows:
```bash
$ cargo interp --help

Usage: protocols-interp [OPTIONS] --protocol <PROTOCOLS_FILE> --transactions <TRANSACTIONS_FILE>

Options:
      --verilog <VERILOG_FILES>...
          Paths to one or more Verilog (.v) files
  -p, --protocol <PROTOCOLS_FILE>
          Path to a Protocol (.prot) file
  -t, --transactions <TRANSACTIONS_FILE>
          Path to a Transactions (.tx) file
  -m, --module <MODULE_NAME>
          Name of the top-level module (if one exists)
  -f, --fst <WAVEFORM_FILE>
          (Optional) Name of the waveform file (.fst) in which to save results
  -v, --verbose...
          Increase logging verbosity
  -q, --quiet...
          Decrease logging verbosity
      --color <COLOR_CHOICE>
          Pass in `--color never` to suppress colored error messages. (By default, error messages are displayed w/ ANSI colors.) [default: auto] [possible values: auto, always, never]
  -n, --no-error-locations
          Whether to suppress location info (source file and label) in error messages
      --max-steps <MAX_STEPS>
          Stop the interpreter if it ever reaches the maximum number of cycles specified with this option
  -h, --help
          Print help
```

Example usage:

```bash
$ cargo interp --verilog tests/adders/adder_d1/add_d1.v \
        --protocol tests/adders/adder_d1/add_d1.prot \
        -t tests/adders/adder_d1/both_threads_pass.tx \
        --verbose
```


## Optional instructions

### Syntax Highlighting (Optional)
This repository contains a TextMate Bundle, which provides syntax highlighting for `.prot` and `.tx` files 
(the `.tx` file format is used to supply a list of transactions to be executed for the interpreter).

**VS Code Installation**:
Add a link to the Protocols VS Code extension directory to your VS Code extensions directory as follows:

```bash
$ cd $HOME/.vscode/extensions
$ ln -s <path to protocols root directory>/tools/protocols-textmate protocols.protocols-0.0.1
```

Then, restart VS Code.

**RustRover Installation:**
Go to `Settings` -> `Editor` -> `TextMate Bundles`. Click the `+` and navigate to `<path to protocols root directory>/tools/protocols-textmate` in your file explorer. 

One confirmed, `protocols` should appear as an entry in the `TextMate Bundles` table.

If the syntax highlighting does not immediately load, restart RustRover.
