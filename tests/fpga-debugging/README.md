# AXI-Stream bugs from Ma et al.'s (ASPLOS '22) artifact

The five sub-directories here correspond to five AXI-Stream bugs from [Ma et al.'s artifact](https://github.com/efeslab/hardware-bugbase/tree/7702e478f4ffdca477273d5a395992ecf006d70f)), 
discussed in section 6.3.2 and Table 3 of the paper. 

For more details about each of these bugs, consult the `README.md` in each individual sub-directory. 

The reconstructor output on the buggy/fixed waveforms can be found in the files in the `.expect` sub-directory:
these are checked using our test suite, and the `just test` command that was run in the artifact evaluation instructions
in the `README` of this repository's root checks that the reconstructor output matches the contents of these `.expect` files.



