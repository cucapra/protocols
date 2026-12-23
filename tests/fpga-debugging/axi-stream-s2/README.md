# axi-stream-s2

The bug in this folder comes from Ma et al.'s ASPLOS 2022 artifact: https://github.com/efeslab/hardware-bugbase/tree/bugs/s2-protocol-violation-axi-stream 

See section 6.3.2 in the ASPLOS paper for more details about this bug, as well as the ZipCPU blog post 
from which the source files originate: https://zipcpu.com/dsp/2020/04/20/axil2axis.html

A more detailed description of the bug is at the bottom of this README. 

All Verilog files in this folder are taken from Ma et al.'s artifact, and all `.fst` waveform files were obtained using the build system in their artifact.

- `s2_buggy.v`: Buggy AXI-Stream Verilog implementation 
- `s2_fixed.v`: Fixed AXI-Stream Verilog implementation 
- `s2_buggy.fst`, `s2_fixed.fst`: Waveforms corresponding to the buggy/fixed implementations 
- `trace_tb.v`: Verilog testbench dependency for the DUT (taken from Ma et al.'s artifact)

## Bug Description

In AXI-Stream, a _stall_ occurs when we observe `valid = 1 && ready = 0` in the same cycle, i.e. the sender has valid data to send, but the receiver is not yet ready to receive it. The AXI-Stream spec says that if there is a stall in the previous cycle, then in the current cycle, `valid` must remain 1, and `data` and `last` must remain stable, i.e. unchanged from the previous cycle. 

In both waveforms below, note that a stall happens during the cycle from 1012ns - 1037ns, since `valid = 1 && ready = 0`, and that we have `last = 0` during this cycle. In the next cycle (1038ns onwards), the buggy waveform sets `last = 1`, violating the requirement that `last` must remain stable, whereas the fixed waveform correctly sets `last = 0` (i.e. `last` remains stable).  

**Buggy waveform:**
<img width="1362" height="159" alt="Screenshot 2026-01-27 at 3 26 19 PM" src="https://github.com/user-attachments/assets/93d78112-7295-4e66-951c-e1aa9e8fd7b4" />

**Fixed waveform:**
<img width="1239" height="155" alt="Screenshot 2026-01-27 at 3 26 50 PM" src="https://github.com/user-attachments/assets/8db24d55-3098-41f9-b4e8-798269fdef12" />


Note: we had to make one small change to `trace_tb.v` so that `reset` does not become 0 (active) at the end of the waveform. This was a one line change in the BNW test-bench, changing `PI_M_AXIS_ARESETN <= 1'b1` to `PI_M_AXIS_ARESETN <= 1'b0` in the last cycle of the waveform.