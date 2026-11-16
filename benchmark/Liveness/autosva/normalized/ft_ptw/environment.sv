// Running-phase reset condition from upstream/ft_ptw/FPV.tcl.
// The case configuration separately requests the startup reset pulse.
module vigil_ptw_environment(input logic rst_ni);
    always_comb ResetReleased: assume (rst_ni === 1'b1);
endmodule
bind ptw vigil_ptw_environment u_vigil_environment (.rst_ni(rst_ni));
