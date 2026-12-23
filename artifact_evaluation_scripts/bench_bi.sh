#!/usr/bin/env bash 

# This shell script uses Hyperfine to measure the wall-clock time of the BI 
# on some large Wishbone waveforms, averaged over 10 runs.

set -uo pipefail   # Set exit code to non-zero if any command fails

# Use first argument (if provided) as the output directory in which to save the benchmark results
# If not provided, default to `artifact_evaluation_scripts/bi_bench_output`
OUTDIR="${1:-artifact_evaluation_scripts/bi_bench_output}"
mkdir -p "$OUTDIR"

names=(
  "reader_data"
  "reader_control"
  "writer_control"
  "writer_data"
  "ethmac"
)

RECONSTRUCTOR=./target/release/reconstruct
WB=examples/wishbone

# Check that `cargo build` was previously ran with the `--release` flag
if [ ! -x "$RECONSTRUCTOR" ]; then
  echo "$RECONSTRUCTOR not found, run cargo build --release first"
  exit 1
fi

ETHMAC_FST="$WB/ethmac.fst"
READER_FST="$WB/wb_stream_reader_tb.fst"
WRITER_FST="$WB/wb_stream_writer_tb.fst"

ETHMAC_ARGS="-p $WB/ethmac.prot --instances tb_ethernet.wb_master.wbm_low_level:Tb_ethernetWb_masterWbm_low_level --wave $ETHMAC_FST --display-hex --show-waveform-time --include-idle"
WB_STREAM_ARGS="-p $WB/wb_stream.prot --show-waveform-time --include-idle"

commands=(
  "$RECONSTRUCTOR -p $WB/wishbone.prot $WB_STREAM_ARGS --wave $READER_FST --instances wb_stream_reader_tb.dut:WishboneData"
  "$RECONSTRUCTOR -p $WB/wishbone.prot $WB_STREAM_ARGS --wave $READER_FST --instances wb_stream_reader_tb.dut:WishboneControl --force-x-to-zero"
  "$RECONSTRUCTOR -p $WB/wishbone.prot $WB_STREAM_ARGS --wave $WRITER_FST --instances wb_stream_writer_tb.dut:WishboneControl --force-x-to-zero"
  "$RECONSTRUCTOR -p $WB/wishbone.prot $WB_STREAM_ARGS --wave $WRITER_FST --instances wb_stream_writer_tb.dut:WishboneData"
  "$RECONSTRUCTOR -p $WB/wishbone.prot $ETHMAC_ARGS"
)

echo "Capturing output in $OUTDIR"
echo "Inferring transaction traces from the following Wishbone benchmarks:"
for i in "${!names[@]}"; do
  name="${names[$i]}"
  cmd="${commands[$i]}"
  echo " -> Running $name benchmark..."
  if ! bash -c "$cmd" > "$OUTDIR/${name}.log" 2> "$OUTDIR/${name}.err.log"; then
    echo "    FAILED (see $OUTDIR/${name}.err.log)"
  fi
done

echo "Now measuring wall-clock time across 10 runs for each Wishbone benchmark ..."
hyperfine_args=(--warmup 1 --min-runs 10 --ignore-failure --export-json "$OUTDIR/timings.json" --export-markdown "$OUTDIR/timings.md")
for name in "${names[@]}"; do
  hyperfine_args+=(-n "$name")
done
for cmd in "${commands[@]}"; do
  hyperfine_args+=("$cmd")
done

hyperfine "${hyperfine_args[@]}"
