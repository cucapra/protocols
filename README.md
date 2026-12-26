# Paso: Specifying RTL Communication as Programs 

This repository contains the artifact for our ASPLOS 2027 paper. The artifact includes:
- The Rust implementation of the Paso language ([`protocols`](./protocols/)), along with the interpreter ([`interp`](./interp/)) and reconstructor ([`reconstruct`](./reconstruct/)) tools described in the paper 
- Waveform (signal trace) files corresponding to fixed/buggy AXI-Stream Verilog implementations, obtained from the [artifact for "Debugging in the Brave New World of Reconfigurable Hardware" (Ma et al. ASPLOS 2022)](https://github.com/efeslab/hardware-bugbase/tree/7702e478f4ffdca477273d5a395992ecf006d70f), along with their corresponding Paso protocols ([`tests/fpga_debugging`](./tests/fpga-debugging/), see the READMEs in each individual sub-folder for further details)
- Waveform files corresponding to open-source Wishbone implementations on GitHub, along with their corresponding Paso protocols ([`examples/wishbone`](./examples/wishbone/))
- Other Paso protocols for various hardware designs, along with their corresponding Verilog implementations ([`examples`](./examples/))
- Benchmarking scripts in Bash and Python for artifact evaluation purposes ([`artifact_evaluation_scripts`](./artifact_evaluation_scripts/))

## Kick the Tyres
To quickly test that the artifact works on your machine, we recommend going through the following steps:
- [Installation](#installation) (estimated 30 minutes to 1 hour)
- [Obtaining the waveform for our largest Wishbone benchmark](#obtaining-the-waveform-for-our-largest-wishbone-benchmark) (estimated 5 minutes)
- [Artifact Setup](#artifact-setup) (estimated 5 minutes)

## Installation

We provide three ways to install all dependencies required for this artifact. 
Feel free to pick your preferred installation method and navigate to the appropriate section of the instructions:
- [Installation via Docker](#installation-via-docker) (Recommended, includes all dependencies)
- [Installation via shell script](#installation-via-shell-script) (Note: manual installation is still required for some dependencies even if the shell script is used)
- [Manual installation](#manual-installation) 

We have tested this artifact with the following versions of these dependencies:
- Rust 1.97.0
- Python 3.12
- uv 0.14.0
- Yosys 0.52
- Just 1.55.1
- Runt 0.4.1
- Hyperfine 1.19.0
- Bash (pre-installed on macOS and most major Linux distributions)

### Installation via Docker 

We have prepared a Docker image where all required dependencies come pre-installed. This image also includes all waveform files required for our benchmarks.

The Docker image is available for both `linux/amd64` and `linux/arm64` platforms: Docker will automatically pick the right version for your machine. 

> [!IMPORTANT]
> If you use Docker, you will need to increase the amount of memory the container is allowed to use via the settings. 
> Based on our experience, around 14 GB of memory should be sufficient: less than that will cause certain benchmarks
> to be killed before completing.
>  
> To increase the memory in the macOS Docker Desktop app, go to `Settings -> Resources`,
> raise the limit to at least 14 GB, apply the change, then restart Docker.
> For Docker on other operating systems, consult these instructions on how to increase the memory limit: 
> https://docs.docker.com/desktop/settings-and-maintenance/settings/

Next, run the following command from the root of the repository (this assumes you already have Docker installed):

```sh
# Remove --rm if you want the container to persist on exit
$ docker run -i -t --rm --pull always ngernest2/paso-artifact
```


You will now have an interactive terminal open in the container! 

To check that the large Wishbone benchmark waveform is included in the Docker image, run the following in the interactive terminal
from the root of the repository:

```sh
$ wc -c examples/wishbone/ethmac.fst
```

You should see something like the following:

```
114651196 examples/wishbone/ethmac.fst
```

This message indicates that the `ethmac.fst` waveform file is approximately 115 MB, which is as expected! 

You can now proceed directly to the [Artifact Setup](#artifact-setup) section of the instructions.

**Note**: Running the benchmarks inside Docker Desktop may affect performance: 
in particular, on large benchmarks, the reconstructor may take longer than running locally on your machine, 
which may influence any wall-clock time measurements.

### Installation via shell script

We provide a shell script that automatically installs *most* (but not all) dependencies required by our artifact. 
(We discuss what still needs to be manually installed shortly.)

> [!NOTE]
> Before using our installation script to install dependencies, you should be aware of some assumptions this script makes and 
> the installation script's limitations:             
> - This script only supports macOS (via Homebrew) and Debian-based Linux distros (with apt-get): it errors and exits immediately if Homebrew / apt-get is not already installed. 
> - This script assumes that Rust is already installed on your system: it errors and exits immediately if Rust is not installed (we do this to avoid the script automatically installing Rust globally on artifact reviewers' machines).
> - This script creates a Python virtual environment using `uv`. 
> - The script assumes your operating system has Bash pre-installed. 
> - This script does *not* install Yosys, as `apt-get` on some Linux releases installs a version of Yosys that is too old 
>   and does not support all features required by our artifact. Thus, Yosys needs to be installed manually after using the installation script 
>   (we include instructions on how to do this).

If you wish to use this script to install most of our artifact's dependencies, follow these instructions:

First, from the root of this repository, run the following script:

```sh
$ ./install.sh
```

If this script completes successfully, you should see the following message:

```sh
Most dependencies installed. Now, install Yosys manually by following the README instructions.
```

On Linux, after the script completes successfully, run the following command so that `uv` is on your `PATH`:

```sh
$ export PATH="$HOME/.local/bin:$PATH"
```

(On macOS, the command above is not necessary, as our installation script installs `uv` using Homebrew. 
Tools installed via Homebrew should already be on your `PATH`, assuming Homebrew is set up properly.)

If you have reached this point and the script completed successfully, proceed straight to the section on [manually installing Yosys](#7-yosys) in our instructions.

### Manual Installation
Note: the instructions below assume a macOS environment with the Homebrew package manager installed. 
On other operating systems, please install these dependencies using an appropriate package manager (e.g., `apt-get` for Linux).

#### 1. Package manager

Ensure you have [Homebrew](https://brew.sh) (for macOS) or apt-get (for Linux) installed. 
(If not, on macOS, follow [these instructions](https://docs.brew.sh/Installation) to install Homebrew.)

#### 2. Rust

Install a recent version of Rust using the [rustup](https://rustup.rs) installer. 
This involves running the following command, then following the on-screen instructions:

```sh
$ curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
```

(This command installs the Rust compiler `rustc` and the `cargo` build system.)

If you already have Rust installed locally on your machine, please make sure it is up to date: 
when in doubt, run `rustup update` to update your version of Rust to the latest. 

#### 3. Python & uv 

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

#### 4. Other dependencies 

Run the following (replace `brew` with another package manager if not on macOS):

```sh
$ brew install hyperfine just cloc
```

This command installs: 
- [Hyperfine](https://github.com/sharkdp/hyperfine), a command-line benchmarking tool
- [Just](https://github.com/casey/just), a command runner
- [cloc](https://github.com/AlDanial/cloc), for counting lines of code

#### 5. Runt 

Run the following command to install our fork of [Runt](https://github.com/rachitnigam/runt), a command-line tool we use for snapshot tests:

```sh
$ cargo install --git https://github.com/Nikil-Shyamsunder/runt.git
```

Runt compares the output of our tools to expected outputs stored in dedicated `.expect` files. 

#### 6. Git LFS and the Waveform File for our Largest Benchmark 

Our largest Wishbone benchmark (`examples/wishbone/ethmac.fst`, 115 MB) is a `.fst` waveform file containing over 31 million clock cycles
which can only be obtained via [Git Large File Storage (LFS)](https://git-lfs.com), unless you are using the provided Docker container or 
ran our installation script from a Git clone of this repository (both of these automatically include this large `.fst` file).

Install Git LFS following the instructions at this link: https://github.com/git-lfs/git-lfs#installing
(Follow the instructions that suit your operating system.)

Run the following command to make sure Git LFS has been installed:

```sh
# This should print out the version number of your Git LFS installation
$ git lfs --version
```

Next, to obtain the waveform file for this Wishbone benchmark, run these commands from the root of this repository:

```sh
# This is a one-time step to tell Git to use Git LFS
$ git lfs install   

# This command downloads the actual waveform file
$ git lfs pull  
```

To double check that the waveform file was successfully pulled, run the following command from the repository root:

```sh
$ wc -c examples/wishbone/ethmac.fst
```

You should see something like the following:

```
114651196 examples/wishbone/ethmac.fst
```

This message indicates that `ethmac.fst` is approximately 115 MB, which is as expected! The waveform file is now available in your local environment.

#### 7. Yosys 

(Note: Yosys needs to be downloaded manually and not via a package manager. This is because in our experience,
package managers on some versions of Linux will download versions of Yosys that are too old and 
do not support all features required by our artifact.) 

We will now install Yosys by obtaining the OSS CAD Suite. 
Download [OSS CAD Suite version `2025-04-10` from GitHub](https://github.com/YosysHQ/oss-cad-suite-build/releases/tag/2025-04-10),
selecting the appropriate version based on your machine's platform. 

Then, follow the [OSS CAD Suite's instructions](https://github.com/YosysHQ/oss-cad-suite-build#installation) to put the binaries on your `PATH`.

If you have installed Yosys successfully, you should be able to run the following Yosys commands without any issue:                
(These commands check that all the Yosys features needed for our artifact are present in your Yosys installation.)

```sh
# This should say 0.52+10
$ yosys -V 

# This should print out a help message, not "No such command or cell type..."
$ yosys -QT -p 'help dffunmap'

# This should print a line containing `-noopt`  
$ yosys -QT -p 'help proc' | grep -e '-noopt'

# This should print a line containing `-x` 
$ yosys -QT -p 'help write_btor' | grep -e '-x'
```

If all the commands above succeed, then you have successfully manually installed the appropriate version of Yosys! 

You can now proceed to [Artifact Setup](#artifact-setup).

## Artifact Setup

First, in the root of this repository, compile the Rust code:

```sh
$ cargo build 
```

This command should succeed and there should be no compilation errors.

Then, from the root of this repository, run the following command (this takes around 3 minutes). 
This runs all unit tests and snapshot tests in our codebase, checking that your local copy of the artifact is working properly. 

```sh
$ just test; echo "Exit code: $?"
```

(Note: `just test` runs `cargo test` under the hood: `cargo test` recompiles the Rust code in "test" mode, as it also needs to compile extra testing harness code in addition to the Rust library code. As a heads-up, later on in the artifact instructions, we will need to recompile the Rust code again with compiler optimizations enabled (via `cargo build --release`) prior to conducting performance measurements.)

If everything works, the output from the testing harness should indicate all tests pass, and the `just test; echo "Exit code: $?"` command above should print `Exit code: 0` at the very end. 

Finally, as an extra sanity check, run the following two commands to make sure the interpreter and reconstructor executables work properly:

```sh
$ cargo interp --help
$ cargo reconstruct --help
```

These two commands print out documentation for the CLI arguments for the interpreter and reconstructor respectively. If both `--help` commands above print out a usage message to stdout, this means both the interpreter & reconstructor work, and the artifact is working properly 
in your environment! 

You can now proceed to the [Artifact Instructions](#artifact-instructions) section below, which discusses how to reproduce various figures from the paper and how you can try out the 
artifact.

## Artifact Instructions

> [!IMPORTANT]
> Before proceeding any further, please recompile the Rust code with compiler optimizations enabled, as some of the following artifact instructions involve performance measurements. To do so, run:
> 
> ```sh 
> $ cargo build --release
> ```
> 
> This command should complete successfully with no compilation errors.


### Measure Lines of Code (LoC) for Paso protocols for various hardware designs (Reproduce Tables 1 and 3)
(This should take 5-10 minutes.)

Run the following script from the root of the repository:

```sh
$ uv run artifact_evaluation_scripts/create_loc_tables.py --working-dir=tables
```

This script reproduces tables 1 & 3 from the paper, storing them as `.txt` files in the `tables` directory. Concretely, this script measures the lines of code for Paso protocols using `cloc` and 
counts the no. of protocols for each of the example hardware designs. 

When this script finishes, you should see in stdout the following message:

```
Wrote to .txt files in the directory `tables`
```

Then, compare the tables with Tables 1 & 3 from the paper by running the following commands. 
The values in the `LoC` and `no. of protocols` columns for these two tables should match 
the corresponding versions in the paper:

```sh
$ cat tables/table1_loc.txt
$ cat tables/table3_loc.txt 
```

### Measure Reconstructor Wall-Clock Time on Wishbone Benchmarks (Reproduce Table 2)

(This takes an estimated 2-3 hours, as we need to run the reconstructor 10 times on each Wishbone benchmark and average wall-clock time measurements.)  


Run the following script from the root of the repository, which reproduces table 2 end-to-end:

```sh 
$ uv run artifact_evaluation_scripts/create_table2.py --working-dir=tables
```

This script first measures the reconstructor's wall-clock time on the 
Wishbone benchmarks in Table 2 using Hyperfine (it does this by invoking `artifact_evaluation_scripts/bench_bi.sh`). 
For each benchmark, the script performs a warmup run, 
then performs 10 runs, measuring the mean/min/max run-time across these 10 runs. 
The transaction traces reported by the reconstructor on these Wishbone waveforms are recorded and then 
analyzed in order to produce the remaining columns in Table 2. 

Concretely, for each metric in Table 2, the script collects the following data:
- "Mean Runtime": The mean reconstructor wall-clock time, averaged across 10 runs
- "Total Cycles": The total no. of clock cycles in the waveform
- "WB Transactions": The no. of transactions in the inferred transaction trace that are `read`s and `write`s (i.e., not `idle` and not `reset`)
- "Idle Cycles": The percentage of all clock cycles in the waveform that correspond to `idle` transactions
- "Mean Tx. Length": The mean no. of clock cycles per `read`/`write` transaction


Then, after the aforementioned script has completed, view the reproduced table, and compare it with Table 2 in the paper:

```sh
$ cat tables/table2.txt
```

**Note**: We expect there to be variation in wall-clock time measurements across different machines, so 
the values for "Mean Runtime" will not match what is presented in the paper. However, we expect the following trends to be visible:
- The "Ethernet" benchmark should have the highest runtime and an order of magnitude larger than the other benchmarks. 
  This is because the Ethernet waveform contains over 31 million clock cycles (as indicated in the "Total Cycles" row), whereas
  the other waveforms contain an order of magnitude fewer clock cycles. 
- If we order the benchmarks from highest mean runtime to lowest, we should see the following:

```
Ethernet > Wishbone Stream Reader Control > Wishbone Stream Reader Data > Wishbone Stream Writer Control > Wishbone Stream Writer Data
```

(The two Wishbone Stream Reader waveforms contain more clock cycles than the two Wishbone Stream Writer waveforms.)

All other measurements should exactly match their corrresponding values in Table 2 in the paper.

### Create Reconstructor Wall-Clock Time vs Waveform Clock Cycles Line Plot (Reproduce Figure 7)

(This takes an estimated 2-3 hours, also because we need to run reconstructor 10 times on each Wishbone benchmark when measuring wall-clock time. Although we also measured the wall-clock time of the reconstructor when reproducing Table 2, 
to reproduce Figure 7 specifically, we need to run the reconstructor with the `--print-time-every-n-cycles` CLI flag, 
which causes it to print the elapsed wall-clock time to stdout after it has processed every N cycles in the waveform. 
To obtain the most accurate wall-clock time measurements, we measure the execution time separately when reproducing Figure 7.)

Run the following script from the root of the repository. This script runs the reconstructor on each of the Wishbone benchmarks 
10 times, averaging the wall-clock time measurements across these runs:

```sh
$ ./artifact_evaluation_scripts/bench_timing_runs.sh 
```

Then, run the following Python scripts (also from the repository root) to 
recreate the line plots in Figure 7. The first script computes mean/min/max
wall-clock time measurements across the 10 runs for each benchmark, while 
the second script creates the actual line plot. 

```sh
$ uv run artifact_evaluation_scripts/summarize_runs.py
$ uv run artifact_evaluation_scripts/plot_timing.py
```

The first script will print out the mean/min/max wall-clock time measurements to stdout.
When the second script finishes, you should see in stdout the following message:

```sh
Wrote to artifact_evaluation_scripts/plots/reconstructor_timing.pdf
```

The resultant line plot is saved in PDF format at the filepath mentioned above.
Open this PDF for the line plot in a file viewer application, and compare it to Figure 7 in the paper. 

Note that the PDF in the artifact use the default Matplotlib font, 
whereas the line plot for Figure 7 in the paper uses the font in the official ASPLOS paper template, 
along with a slightly different layout for the legend. These differences are only cosmetic. 

Now, we discuss how to interpret the line plots that you see.

**Interpreting the line plot**:
We expect specific wall-clock time measurements to vary on different machines. However, we expect the following trends to be visible from the line plot. 

Firstly, as we increase the number of protocol definitions in the input Paso files provided to the reconstructor, it takes more time for the reconstructor to process the same portion of the waveform. Visually, this means that:
- For **Wishbone Stream** (top line plot), each of the blue lines (representing the runs with all 17 Wishbone protocols supplied to the reocnstructor) should have steeper gradients than each of the corresponding green lines (representing the runs where only the 3 or 4 protocols that actually appear in the waveform are supplied)
  + Note that the "Write Data" and "Write Control" waveforms are shorter (91,000 clock cycles) than the "Reader Control" and "Reader Data" waveforms (31 million clock cycles), so the "Write Data/Control" lines finish sooner than the "Reader Data/Control" ones.
- For **OpenCores Ethernet** (bottom line plot), the line labelled "All 17 Wishbone Protocols" should have a steeper gradient than the line labelled "5 protocols".

Secondly, we should see that the reconstructor runtime scales proportionally (roughly linearly) with the number of clock cycles in the waveform. 

### Inspect Reconstructor Output for Wishbone Bug (Reproduce Figure 8)

(This should take around 10 minutes.)

Run the following command from the root of the repository:

```sh
$ ./target/release/reconstruct -p examples/wishbone/wishbone.prot -p examples/wishbone/antmicro_litex.prot \
  --wave tests/antmicro/sram_incrementing/test_sram_incrementing_16_0_2.fst \
  --instances tb.dut:LitexWishbone --display-hex --show-waveform-time --time-unit ns
```

In stdout, you should see the following output from the reconstructor:

```
// trace 0
trace {
    reset();  // [time: 20ns -> 30ns]
    reset();  // [time: 30ns -> 40ns]
    reset();  // [time: 40ns -> 50ns]
}
error: [read_burst_increment_wrap_8@41] executing step 9 of the transaction: 04000008 != 04000000
    ┌─ examples/wishbone/wishbone.prot:489:9
    │
489 │         self.ADR := start_addr[31:5] ## (start_addr[4:2] + iter_count::<u3>()) ## start_addr[1:0];
    │         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ [read_burst_increment_wrap_8@41] executing step 9 of the transaction: 04000008 != 04000000
```
(Rest of error message omitted for brevity)

Compare this error message with Figure 8 in the paper: they should look relatively similar. Crucially, in both error messages, the reconstructor fails at the same line in the protocol definition with the same signal values (04000000 vs 04000008).

The key difference is that Figure 8 in the paper omits line numbers and represents the error using English ("expected DUT.addr = 0x04000000 but got 0x04000008"), whereas the artifact error message reports it using a more compact notation (`04000008 != 04000000`). Additionally, Figure 8 in the paper represents the timestamp in the waveform at which the reconstructor failed ("500ns"), whereas the artifact's output displays transactions that were inferred succesfully (along with their timestamps) prior to the erroring transaction,
followed by the error message.

### Inspect Reconstructor Output for AXI-Stream Bugs from Ma et al.'s artifact (Reproduce Figure 9)

(This should take around 10-15 minutes.)

Figure 9 depicts the reconstructor output on the waveforms produced by buggy and fixed 
versions of the same example AXI-Stream implementation, taken from Ma et al.'s ASPLOS 2022 artifact (called `axi-stream-s2` in their artifact). Here, we provide the instructions to reproduce Figure 9.


**Inspecting the Verilog files**:

For context, we include the Verilog files corresponding to the buggy/fixed implementations at [`s2_buggy.v`](./tests/fpga-debugging/axi-stream-s2/s2_buggy.v) and [`s2_fixed.v`](./tests/fpga-debugging/axi-stream-s2/s2_fixed.v) in this repository (these Verilog files are taken from Ma et al.'s artifact). To see the diff between these two Verilog files,
run the following command from the root of this repository:

```sh
$ diff tests/fpga-debugging/axi-stream-s2/s2_buggy.v tests/fpga-debugging/axi-stream-s2/s2_fixed.v
```

You should see the following output:

```diff
180c180,181
<               axis_tlast_delay <= axis_tlast;
---
>               if (!axis_tvalid_delay || M_AXIS_TREADY)
>                       axis_tlast_delay <= axis_tlast;
```

**Inspecting the reconstructor output on the buggy/fixed waveforms**:

First, run the reconstructor on the buggy waveform (from the repository root):

```bash
$ ./target/release/reconstruct -p tests/fpga-debugging/axi-stream-s2/s2.prot --wave tests/fpga-debugging/axi-stream-s2/s2_buggy.fst \
  --instances TOP.testbench.UUT:AXISManager --sample-posedge TOP.testbench.UUT.M_AXIS_ACLK --show-waveform-time --time-unit ns
```

In stdout, you should see the following output from the reconstructor:

```
// trace 0
trace {
    reset();  // [time: 0ns -> 12.5ns]
    recv(1, 15, 0, 0);  // [time: 12.5ns -> 887.5ns]
    recv(2, 15, 0, 0);  // [time: 887.5ns -> 912.5ns]
    recv(3, 15, 0, 0);  // [time: 912.5ns -> 937.5ns]
    recv(4, 15, 0, 0);  // [time: 937.5ns -> 962.5ns]
    recv(5, 15, 0, 0);  // [time: 962.5ns -> 987.5ns]
    recv(6, 15, 0, 0);  // [time: 987.5ns -> 1012.5ns]
}
error: [recv@411?] executing step 1 of the transaction: 1 != 0
   ┌─ tests/fpga-debugging/axi-stream-s2/s2.prot:50:7
   │
50 │       assert_eq(DUT.M_AXIS_TLAST, is_last);
   │       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ [recv@411?] executing step 1 of the transaction: 1 != 0
```
(Rest of error message omitted for brevity)

Compare this error message with Figure 9a in the paper: they should look relatively similar. Crucially, in both error messages, the reconstructor fails at the same line in the protocol definition with the same signal values (1 vs 0).

The key difference is that Figure 9a in the paper omits line numbers, uses simplified variable names, and represents the error using English ("expected DUT.tlast = 0 but got DUT.tlast = 1"), 
whereas the artifact error message uses a more compact notation ("1 != 0"). Additionally, Figure 9a in the paper represents the precise timestamp in the waveform at which the reconstructor failed ("1037.5 ns"), whereas the artifact's output displays transactions that were inferred succesfully (along with their timestamps) prior to the erroring transaction,
followed by the error message.


Then, run the reconstructor on the fixed waveform (also from the repository root):

```sh
$ ./target/release/reconstruct -p tests/fpga-debugging/axi-stream-s2/s2.prot --wave tests/fpga-debugging/axi-stream-s2/s2_fixed.fst \
  --instances TOP.testbench.UUT:AXISManager --sample-posedge TOP.testbench.UUT.M_AXIS_ACLK --show-waveform-time --time-unit ns
```

In the reconstructor output (in stdout), you should see a transaction trace being successfully inferred, matching Figure 9b in the paper.
You should see the following in stdout:

```
// trace 0
trace {
    reset();  // [time: 0ns -> 12.5ns]
    recv(1, 15, 0, 0);  // [time: 12.5ns -> 887.5ns]
    recv(2, 15, 0, 0);  // [time: 887.5ns -> 912.5ns]
    recv(3, 15, 0, 0);  // [time: 912.5ns -> 937.5ns]
    recv(4, 15, 0, 0);  // [time: 937.5ns -> 962.5ns]
    recv(5, 15, 0, 0);  // [time: 962.5ns -> 987.5ns]
    recv(6, 15, 0, 0);  // [time: 987.5ns -> 1012.5ns]
}
```

Note: for presentation purposes, Figure 9b in the paper only includes the first and third arguments (`data` and `is_last`) to the `recv` transcation. Figure 9b in the apepr omits second and fourth arguments to the `recv` transaction, which respectively represent the `strb` bitmask (part of the AXI-Stream spec) and the no. of cycles of backpressure.
(If you are curious, you can navigate to [tests/fpga-debugging/axi-stream-s2/s2.prot](./tests/fpga-debugging/axi-stream-s2/s2.prot) to see the full protocol definition.) Moreover, Figure 9b in the paper includes the names of the transaction arguments for clarity. 
Our artifact does not print the names of transaction arguments. However, all transaction argument *values* 
and transaction timestamps should match Figure 9b in the paper.

Thus, we see that the reconstructor reports a protocol violation error on the buggy waveform (corresponding to Figure 9a),
and successfully infers a transaction trace from the fixed waveform (corresponding to Figure 9b). 

## (Optional) Example: editing Paso protocols and using the Paso interpreter and reconstructor

In this section, we will walk through an example Paso protocol, and demonstrate how changing the source Paso program 
leads to different output from both the interpreter and reconstructor. 

The purpose of this section is to demonstrate how one can reuse the Paso artifact and edit Paso programs. 

As our running example, we will use a Paso protocol for an adder. 
There are two versions of the adder:

| | Adder that produces its output after 1 cycle | Adder that produces its output after 2 cycles |
|---|---|---|
| Verilog (input to the interpreter) | `tests/adders/adder_d1/add_d1.v` | `tests/adders/adder_d2/add_d2.v` |
| Waveform (input to the reconstructor) | `tests/adders/add_d1.fst` | `tests/adders/add_d2.fst` |

In addition, the interpreter also takes in a `.tx` file specifying the transactions that it ought 
to execute on the Design under Test (DUT). For example purposes, we will use the tx file 
`tests/adders/adder_d1/both_threads_pass.tx`, which contains these two transactions:

```
trace {
    add(1, 2, 3);
    add(4, 5, 9);
}
```

1. First, create a copy of the Paso protocol for the 1-cycle adder that you can edit -- we call this file `my_add.prot`

```sh
# Run this from the repository root
$ cp tests/adders/add_d1.prot my_add.prot
```

2a. Then, run the interpreter, feeding it the protocol specification, the Verilog file and the transaction file:

```bash
$ ./target/release/protocols-interp --protocol my_add.prot \
    --verilog tests/adders/adder_d1/add_d1.v \
    --transactions tests/adders/adder_d1/both_threads_pass.tx
```

You should see the following output:

```sh
Trace 0 executed successfully!
```

2b. Then, run the reconstructor on the waveform (`add_d1.fst`) for the adder, giving it the same protocol specification:

```sh
$ ./target/release/reconstruct --protocol my_add.prot \
    --wave tests/adders/add_d1.fst --instances add_d1:Adder
```

You should see the following:

```
// trace 0
trace {
    add(1, 2, 3);
    add(4, 5, 9);
}
```

Note that the reconstructor successfully inferred the same transactions as the ones that were given to the interpreter!

3. Now, run the interpreter on the Verilog implementation for the 2-cycle adder, but still give it the protocol spec 
for the 1-cycle adder :

```sh
$ ./target/release/protocols-interp --protocol my_add.prot \
    --verilog tests/adders/adder_d2/add_d2.v \
    --transactions tests/adders/adder_d1/both_threads_pass.tx
```

You should now see an error:

```
error: The two expressions did not evaluate to the same value (in transaction `add(1, 2, 3)`)
   ┌─ my_add.prot:14:13
   │
14 │   assert_eq(s, DUT.s);
   │             ^^^^^^^^ LHS Value: 3, RHS Value: 0
```

This error occurs, since the protocol specification in `my_add.prot` says that the output is available after one cycle,
but the Verilog implementation only produces the output after two cycles! (After one cycle, the output port is still zero.)

4. Now, edit `my_add.prot` by adding a new line containing `step();` between line 13 (`DUT.b := X;`) and line 14 (`assert_eq(s, DUT.s);`). The resultant protocol should look like this:

```
12    DUT.a := X;
13    DUT.b := X;
14 +  step();   // This is the new line that is added
15    assert_eq(s, DUT.s);
```

Then, run the interpreter with this newly edited `my_add.prot` file on the 2-cycle adder implementation:

```sh
$ ./target/release/protocols-interp --protocol my_add.prot \
    --verilog tests/adders/adder_d2/add_d2.v \
    --transactions tests/adders/adder_d1/both_threads_pass.tx
```

The interpreter should now succeed, and you should see the following output:

```
Trace 0 executed successfully!
```

5. Next, we will see how edits to a Paso protocol specification can change the reconstructor output. 
Make a copy of the original protocol and call it `always_add_zero.prot`:

```sh
$ cp tests/adders/add_d1.prot always_add_zero.prot
```

Edit this protocol so that it always adds zero to the input operand `a`, by removing the protocol argument `b` and 
assigning `0` to `DUT.b` as follows:


```
prot add<DUT: Adder>(a: u32, s: u32) {
  DUT.a := a;
  DUT.b := 32'd0;
  ... // Rest of the protocol left unchanged
```

Then, run the reconstructor with this edited protocol file on the waveform for the 1-cycle adder:

```sh
$ ./target/release/reconstruct --protocol always_add_zero.prot \
    --wave tests/adders/add_d1.fst --instances add_d1:Adder
```

You should see an error message from the reconstructor like this:

```
// trace 0
trace {
}
error: [add@0] executing step 0 of the transaction: 00000002 != 00000000
   ┌─ my_add_const.prot:10:3
   │
10 │   DUT.b := 32'd0;
   │   ^^^^^^^^^^^^^^^ [add@0] executing step 0 of the transaction: 00000002 != 00000000
```

To understand why this error occurs, it is helpful to inspect the waveform using a waveform viewer. 
We recommend using [Surfer](https://surfer-project.org), an open source waveform viewer that works in a web browser.

Open [https://app.surfer-project.org](https://app.surfer-project.org) in a web browser 
to access the Surfer web UI, click `File -> Open File`, and upload the file 
`tests/adders/add_d1.fst` from this repository.

Next, click on the `add_d1` scope on top left hand side of the Surfer UI (underneath `Scope`), 
then click on the signals `a`, `b`, and `s` underneath `Variables` on the bottom left hand side of the Surfer UI. 
The Surfer UI should look something like this:

<img src="surfer_add_d1_waveform_screenshot.png" alt="Screenshot from Surfer showing the first cycle of a waveform" width="700">

(Note: to get your Surfer UI to match the screenshot above exactly, you may need to use your cursor to click on the part of the UI where the red line appears.)

Inspecting the waveform,
we see that the signal `b` is 2 during the first cycle, but the protocol specification says `DUT.b` is 0, contradicting the waveform data.
Thus, the reconstructor reports an error when it encounters the assignment of 0 to DUT.b.

## (Optional) Syntax Highlighting 
In this repository, we also include extensions (TextMate Bundles) for the VS Code and RustRover editors that provide syntax highlighting 
for the `.prot` and `.tx` files used in the Paso language (the `.tx` file format is used to supply a list of transactions to be executed for the interpreter).

**VS Code Installation**:
Run the following commands to add the Paso syntax highlighting extension to your local VS Code environment 
(note: we have only tested the following commands on MacOS):

```bash
$ cd $HOME/.vscode/extensions
$ ln -s <path to Paso artifact root directory>/tools/protocols-textmate protocols.protocols-0.0.1
```

Then, restart VS Code.

**RustRover Installation:**
Go to `Settings` -> `Editor` -> `TextMate Bundles`. Click the `+` and navigate to `<path to Paso artifact root directory>/tools/protocols-textmate` in your file explorer. 

One confirmed, `protocols` should appear as an entry in the `TextMate Bundles` table.

If the syntax highlighting does not immediately load, restart RustRover.
