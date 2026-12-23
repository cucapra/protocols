# axi-stream-s2

The bug in this folder comes from Ma et al.'s ASPLOS 2022 artifact: https://github.com/efeslab/hardware-bugbase/tree/bugs/s2-protocol-violation-axi-stream 

See section 6.3.2 in the ASPLOS paper for more details about this bug, as well as the ZipCPU blog post 
from which the source files originate: https://zipcpu.com/dsp/2020/04/20/axil2axis.html

All Verilog files are taken from Ma et al.'s artifact, and all `.fst` waveform files were obtained using the build system in their artifact.

- `s2_buggy.v`: Buggy AXI-Stream Verilog implementation 
- `s2_fixed.v`: Fixed AXI-Stream Verilog implementation 
- `s2_buggy.fst`, `s2_fixed.fst`: Waveforms corresponding to the buggy/fixed implementations 
