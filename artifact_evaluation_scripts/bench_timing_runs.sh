#!/usr/bin/env bash

# This shell script collects the data required for Figure 7 in the paper, which plots 
# the reconstructor's wall-clock time against the no. of waveform clock cycles processed,
# for various long Wishbone waveforms. Measurements are averaged over 10 runs.

set -uo pipefail   # Set exit code to non-zero if any command fails

RECONSTRUCT="${RECONSTRUCT:-./target/release/reconstruct}"
RUNS="${RUNS:-10}"
OUTDIR="${1:-artifact_evaluation_scripts/timing_runs}"
AE_SCRIPTS=artifact_evaluation_scripts
WB=examples/wishbone

ETHMAC_INSTANCES=tb_ethernet.wb_master.wbm_low_level:Tb_ethernetWb_masterWbm_low_level
ETHMAC_WAVE="$WB/ethmac.fst"
READER_WAVE="$WB/wb_stream_reader_tb.fst"
WRITER_WAVE="$WB/wb_stream_writer_tb.fst"

ETHMAC_ARGS="-p $WB/ethmac.prot --instances $ETHMAC_INSTANCES --wave $ETHMAC_WAVE --print-time-every-n-cycles 10000"
WB_STREAM_ARGS="-p $WB/wb_stream.prot --print-time-every-n-cycles 100"

names=(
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

suffixes=(
  ""
  ""
  "_100"
  "_100"
  "_100"
  "_100"
  "_100"
  "_100"
  "_100"
  "_100"
)

commands=(
  "-p $WB/wishbone.prot $ETHMAC_ARGS"
  "-p $AE_SCRIPTS/ethmac_wishbone_reduced.prot $ETHMAC_ARGS"
  "-p $WB/wishbone.prot $WB_STREAM_ARGS --wave $READER_WAVE --instances wb_stream_reader_tb.dut:WishboneData"
  "-p $WB/wishbone.prot $WB_STREAM_ARGS --wave $READER_WAVE --instances wb_stream_reader_tb.dut:WishboneControl --force-x-to-zero"
  "-p $WB/wishbone.prot $WB_STREAM_ARGS --wave $WRITER_WAVE --instances wb_stream_writer_tb.dut:WishboneData"
  "-p $WB/wishbone.prot $WB_STREAM_ARGS --wave $WRITER_WAVE --instances wb_stream_writer_tb.dut:WishboneControl --force-x-to-zero"
  "-p $AE_SCRIPTS/wb_reader_data_reduced.prot $WB_STREAM_ARGS --wave $READER_WAVE --instances wb_stream_reader_tb.dut:WishboneData"
  "-p $AE_SCRIPTS/wb_control_reduced.prot $WB_STREAM_ARGS --wave $READER_WAVE --instances wb_stream_reader_tb.dut:WishboneControl --force-x-to-zero"
  "-p $AE_SCRIPTS/wb_writer_data_reduced.prot $WB_STREAM_ARGS --wave $WRITER_WAVE --instances wb_stream_writer_tb.dut:WishboneData"
  "-p $AE_SCRIPTS/wb_control_reduced.prot $WB_STREAM_ARGS --wave $WRITER_WAVE --instances wb_stream_writer_tb.dut:WishboneControl --force-x-to-zero"
)

mkdir -p "$OUTDIR"

for c in "${!names[@]}"; do
  name="${names[$c]}"
  suffix="${suffixes[$c]}"
  read -r -a args <<< "${commands[$c]}"

  echo "[$(date '+%H:%M:%S')] $name warmup"
  "$RECONSTRUCT" "${args[@]}" >/dev/null 2>&1
  status=$?
  if [ $status -ne 0 ]; then
    echo "$name warmup failed with exit code $status"
  fi

  for i in $(seq -w 1 "$RUNS"); do
    out="$OUTDIR/${name}_run${i}${suffix}.csv"
    echo "[$(date '+%H:%M:%S')] $name run $i -> $out"
    "$RECONSTRUCT" "${args[@]}" >/dev/null 2>"$out"
    status=$?
    if [ $status -ne 0 ]; then
      echo "$name run $i failed with exit code $status"
    fi
  done
done
