// Running-phase reset condition from upstream/ft_tlb/FPV.tcl.
// The case configuration separately requests the startup reset pulse.
module vigil_tlb_environment(input logic rst_ni);
    always_comb ResetReleased: assume (rst_ni === 1'b1);
endmodule
bind tlb vigil_tlb_environment u_vigil_environment (.rst_ni(rst_ni));
