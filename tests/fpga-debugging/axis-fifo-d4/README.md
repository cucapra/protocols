# D4 - Buffer Overflow - Frame FIFO

The DUT is an [AXI-Stream adapter](https://github.com/alexforencich/verilog-axis/commit/9cca78bc7c082b1bff9dd4168fac4841dd47b03b) which converts 64-bit input data into 8-bit output chunks over multiple cycles. The input data stream alternates between two byte patterns, namely `0xAB` and `0xCD`.

All Verilog files in this folder are taken from Ma et al.'s artifact, and all `.fst` waveform files were obtained using the build system in their artifact.

- `d4_buggy.v`: Buggy AXI-Stream Verilog implementation 
- `d4_fixed.v`: Fixed AXI-Stream Verilog implementation 
- `d4_buggy.fst`, `d4_fixed.fst`: Waveforms corresponding to the buggy/fixed implementations 
- `d4_axis_fifo_wrapper.v`: Simple Verilog wrapper module for the DUT, used only for pin renaming

For more details, see the documentation about this bug in Ma et al.'s artifact: 
https://github.com/efeslab/hardware-bugbase/blob/bugs/d4-buffer-overflow-frame-fifo/README.md

## Background for bug
AXI-Stream has a `TKEEP` signal, which is a byte-valid signal indicating which bytes in `TDATA` contain meaningful data. `TKEEP` is useful in a streaming setting, since we need to know which bytes are for the actual payload vs are just padding.

## Bug Description

The module fails to properly determine the final cycle of the data transfer when `TKEEP` changes at a cycle boundary (e.g. `TKEEP = 1` in the current cycle but becomes 0 at the next cycle). This causes the `TLAST` signal (which is 1 if the current byte in the data transfer is the final byte) to be asserted for one cycle to many, causing a spurious byte transfer. 

In the fixed waveform, at 200ns, `tkeep` remains stable at 1, and `tlast` changes from 0 to 1, i.e. the module correctly recognizes that the data being sent is the last valid byte. However, in the buggy waveform, at 200ns, `tlast` remains 0 and doesn't become 1 until 225ns (one cycle too late), causing one spurious byte (`171 = 0xCD`) to be sent from 225ns onwards. 

**Buggy waveform**:

<img width="1353" height="147" alt="Screenshot 2026-01-28 at 2 03 16 PM" src="https://github.com/user-attachments/assets/66da0088-9fa1-43e0-97a0-9d858783529c" />

**Fixed waveform**:

<img width="1447" height="169" alt="Screenshot 2026-01-28 at 2 03 45 PM" src="https://github.com/user-attachments/assets/5b4acf88-617a-44e8-9717-037896ff80a6" />