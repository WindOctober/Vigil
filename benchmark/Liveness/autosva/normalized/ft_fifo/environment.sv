// Running-phase reset condition from upstream/ft_fifo/FPV.tcl.
// Both FIFO cases execute clocked startup in case.json. This running premise
// alone does not initialize the FIFO or its monitor registers.
module vigil_fifo_environment(input logic rst_n);
    always_comb ResetReleased: assume (rst_n === 1'b1);
endmodule
bind fifo vigil_fifo_environment u_vigil_environment (.rst_n(rst_n));
