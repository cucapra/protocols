# D11 - Failure-to-Update - Frame FIFO

The DUT is an AXI-Stream FIFO, and the bug occurs when flags associated with the reset transaction in the Verilog fail to be reset to 0, causing the FIFO to be unable to accept new push-es after a reset.

For more details, refer to the documentation in Ma et al.'s artifact about this bug: 
https://github.com/ngernest/hardware-bugbase/blob/04250b9f01e5cf40e64a7d3bb271daf69f583107/d11-failure-to-update-frame-fifo/README.md

All Verilog files in this folder are taken from Ma et al.'s artifact, and all `.fst` waveform files were obtained using the build system in their artifact.

- `d11_buggy.v`: Buggy AXI-Stream Verilog implementation 
- `d11_fixed.v`: Fixed AXI-Stream Verilog implementation 
- `d11_buggy.fst`, `d11_fixed.fst`: Waveforms corresponding to the buggy/fixed implementations 
- `d11_tb.v`: Verilog testbench dependency for the DUT
