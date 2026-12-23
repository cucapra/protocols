# axi-lite-s1 

The bug in this folder comes from Ma et al.'s ASPLOS 2022 artifact: https://github.com/efeslab/hardware-bugbase/tree/bugs/s1-protocol-violation-axi-lite

The DUT is an AXI-Lite implementation. For more details about this bug, refer to the following links:
- The documentation in Ma et al.'s artifact: https://github.com/efeslab/hardware-bugbase/tree/bugs/s1-protocol-violation-axi-lite/README.md 
- The ZipCPU blog post from which the Verilog files originate (see Fig 4 - Fig 5 in the blogpost): https://zipcpu.com/formal/2018/12/28/axilite.html
(At a high-level, the bug is that for both reads and writes, the DUT allows 2 requests, but only acknowledges the 2nd request, so the 1st request is "dropped".)

Note: in Ma et al.'s artifact, there are two testbench files representing two different workloads:
- Workload 1: https://github.com/efeslab/hardware-bugbase/blob/bugs/s1-protocol-violation-axi-lite/rtl/trace_tb0.v
- Workload 2: https://github.com/efeslab/hardware-bugbase/blob/bugs/s1-protocol-violation-axi-lite/rtl/trace_tb1.v
The difference is that workload 1 exercises writes, while workload 2 exercises reads. The bug appears in both workloads. 

All Verilog files in this folder are taken from Ma et al.'s artifact, and all `.vcd` waveform files were obtained using the build system in their artifact.

- `s1_buggy.v`: Buggy AXI-Lite Verilog implementation 
- `s1_fixed.v`: Fixed AXI-Lite Verilog implementation 
- `s1_buggy_workload1.vcd`, `s1_fixed_workload1.vcd`, `s1_buggy_workload2.vcd`, `s1_fixed_workload2.vcd`: Waveforms corresponding to the buggy/fixed implementations across the two workloads, obtained using Ma et al.'s artifact

Note: as this particular bug affects both reads and write transactions and the DUT is an AXI-Lite implementation 
(as opposed to AXI-Stream), we have two separate `.prot` files, `s1_read.prot` and `s1_write.prot` that respectively describe the read/write 
channels. (This is necessary as our current interpreter implementation only supports `.prot` files that contain one single `struct`, where 
a `struct` corresponds to the DUT interface.) We provide both `.prot` files to the reconstructor so that we can infer both read and write transactions from the waveform. 

Note: in the `expect` files for the reconstructor (in the `expects` folder), we will see traces corresponding to the two `struct`s (`WriteSubordinate` and `ReadSubordinate`) across the two `.prot` files. The first set of traces corresponds to `WriteSubordinate`, while the second set of traces (starting from the second occurrence of `trace 0` in the `.expect` file) corresponds to `ReadSubordinate`.




