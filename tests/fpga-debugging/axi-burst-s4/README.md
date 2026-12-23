# Protocol Violation - AXI Burst Bug

Source: https://github.com/jbush001/NyuziProcessor/commit/b44966bcf0f79621d45acc14751eed6a26255d91?branch=b44966bcf0f79621d45acc14751eed6a26255d91&diff=split

This bug comes from an AXI bus in a GPU processor codebase (https://github.com/jbush001/NyuziProcessor). 
In the buggy waveform, the `wlast` signal (which indicates whether a beat in a write burst is the final beta) is 
not asserted during the final beat of a data transfer in a write request. This violates the AXI spec 
(note that this is AXI4, not AXI-Lite, as this bug concerns burst data transfers). 

This bug was included in the [spreadsheet of bugs from the Brave New World repo](https://docs.google.com/spreadsheets/d/1GonADjkm878iRs2noQFXW5AidY4KiiJfTPJyIq-3Z4I/edit?gid=0#gid=0),
but not included in their artifact (their artifact only includes a subset of bugs in the spreadshset, namely 20 bugs out of all 68 bugs in the spreadsheet).

Following the naming convention of the other bugs in the Brave New World artifact, we call this bug `s4` 
(after `s1-s3` which are the other three Protocol Violation bugs in their artifact). 

## Files

- `s4_buggy.sv` / `s4_fixed.sv`: buggy & fixed versions of the original SystemVerilog DUT (`l2_axi_bus_interface.sv` in the source repo) 

- `s4_buggy.v` / `s4_fixed.v`: Verilog translations of the above files, translated using the
  [sv2v](https://github.com/zachjs/sv2v) tool. For simplicity, the `axi4_interface.masteraxi_bus` interface 
  port in the source SystemVerilog file has been mechanically flattened into individual ports 
  (`m_awaddr`, `m_wlast`, `s_wready`, ...) with the same names/ports/bitwidths.

- `defines.sv` / `config.sv`: dependencies for the DUT:
  + `defines.sv` contains the definition for the `axi4_interface` interface
  + `config.sv` defines various macros (e.g. `` `AXI_DATA_WIDTH ``)

- `s4_buggy.vcd` / `s4_fixed.vcd`: Waveforms for the buggy & fixed DUTs, obtained from the link above
  (AXI signals live under the `axi_bus` interface scope inside the `l2_axi_bus_interface` instance.
  The signal `axi_bus.<signal>` corresponds to `<signal>` in the translated Verilog file)

