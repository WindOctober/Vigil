// Running-phase reset from upstream/hw/formal/tools/jaspergold/fpv.tcl.
// Startup reset is applied separately by the case configuration.
module vigil_arbiter_environment(input logic rst_ni);
    always_comb ResetReleased: assume (rst_ni === 1'b1);
endmodule
bind prim_arbiter_tree_tb vigil_arbiter_environment u_vigil_environment (.rst_ni(rst_ni));
