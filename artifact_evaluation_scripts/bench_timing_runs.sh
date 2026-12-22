#!/usr/bin/env bash

# This shell script collects the data required for Figure 7 in the paper, which plots 
# the reconstructor's wall-clock time against the no. of waveform clock cycles processed,
# for various long Wishbone waveforms. Measurements are averaged over 10 runs.

# Note: this script is different from `bench_bi.sh` in that it runs the reconstructor with 
# the `--print-time-every-n-cycles` CLI flag, which causes it to print the elapsed wall-clock time
# to stdout after it has processed every N cycles in the waveform. 

# Set exit code to non-zero if any command fails
set -uo pipefail   

RECONSTRUCTOR=./target/release/reconstruct

# Check that `cargo build` was previously ran with the `--release` flag
if [ ! -x "$RECONSTRUCTOR" ]; then
  echo "$RECONSTRUCTOR not found, run cargo build --release first"
  exit 1
fi

NUM_TRIALS=10
OUTDIR="${1:-artifact_evaluation_scripts/timing_runs}"
AE_SCRIPTS=artifact_evaluation_scripts
WB=examples/wishbone

ETHMAC_INSTANCES=tb_ethernet.wb_master.wbm_low_level:Tb_ethernetWb_masterWbm_low_level
ETHMAC_FST="$WB/ethmac.fst"
READER_FST="$WB/wb_stream_reader_tb.fst"
WRITER_FST="$WB/wb_stream_writer_tb.fst"

ETHMAC_ARGS="-p $WB/ethmac.prot --instances $ETHMAC_INSTANCES --wave $ETHMAC_FST --print-time-every-n-cycles 10000"
WB_STREAM_ARGS="-p $WB/wb_stream.prot --print-time-every-n-cycles 100"

wishbone_dut_names=(
  "ethmac_full"
  "ethmac_reduced"
  "wb_reader_WishboneData_full"
  "wb_reader_WishboneControl_full"
  "wb_writer_WishboneData_full"
  "wb_writer_WishboneControl_full"
  "wb_reader_WishboneData_reduced"
  "wb_reader_WishboneControl_reduced"
  "wb_writer_WishboneData_reduced"
  "wb_writer_WishboneControl_reduced"
)

commands=(
  "-p $WB/wishbone.prot $ETHMAC_ARGS"
  "-p $AE_SCRIPTS/ethmac_wishbone_reduced.prot $ETHMAC_ARGS"
  "-p $WB/wishbone.prot $WB_STREAM_ARGS --wave $READER_FST --instances wb_stream_reader_tb.dut:WishboneData"
  "-p $WB/wishbone.prot $WB_STREAM_ARGS --wave $READER_FST --instances wb_stream_reader_tb.dut:WishboneControl --force-x-to-zero"
  "-p $WB/wishbone.prot $WB_STREAM_ARGS --wave $WRITER_FST --instances wb_stream_writer_tb.dut:WishboneData"
  "-p $WB/wishbone.prot $WB_STREAM_ARGS --wave $WRITER_FST --instances wb_stream_writer_tb.dut:WishboneControl --force-x-to-zero"
  "-p $AE_SCRIPTS/wb_reader_data_reduced.prot $WB_STREAM_ARGS --wave $READER_FST --instances wb_stream_reader_tb.dut:WishboneData"
  "-p $AE_SCRIPTS/wb_control_reduced.prot $WB_STREAM_ARGS --wave $READER_FST --instances wb_stream_reader_tb.dut:WishboneControl --force-x-to-zero"
  "-p $AE_SCRIPTS/wb_writer_data_reduced.prot $WB_STREAM_ARGS --wave $WRITER_FST --instances wb_stream_writer_tb.dut:WishboneData"
  "-p $AE_SCRIPTS/wb_control_reduced.prot $WB_STREAM_ARGS --wave $WRITER_FST --instances wb_stream_writer_tb.dut:WishboneControl --force-x-to-zero"
)

mkdir -p "$OUTDIR"

for c in "${!wishbone_dut_names[@]}"; do
  dut_name="${wishbone_dut_names[$c]}"
  read -r -a args <<< "${commands[$c]}"

  # Run reconstructor once for warmup
  echo "[$(date '+%H:%M:%S')] $dut_name warmup"
  "$RECONSTRUCTOR" "${args[@]}" >/dev/null 2>&1
  status=$?
  if [ $status -ne 0 ]; then
    echo "$dut_name warmup run failed with exit code $status"
  fi

  # Run reconstructor 10 times for each of the Wishbone benchmarks,
  # saving the measurements in a separate CSV for each trial
  for i in $(seq -w 1 "$NUM_TRIALS"); do
    output_file="$OUTDIR/${dut_name}_run${i}.csv"
    echo "[$(date '+%H:%M:%S')] $dut_name run $i -> $output_file"
    "$RECONSTRUCTOR" "${args[@]}" >/dev/null 2>"$output_file"
    status=$?
    if [ $status -ne 0 ]; then
      echo "$dut_name run $i failed with exit code $status"
    fi
  done
done
