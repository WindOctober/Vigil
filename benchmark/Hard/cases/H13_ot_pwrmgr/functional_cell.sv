// Functional (no fault injection) sparse-state storage. Same update/reset
// as PRIM_FLOP_A, the upstream SIMULATION driver's definition.
module prim_sparse_fsm_flop #(parameter type StateEnumT=logic,
 parameter int Width=1, parameter logic [Width-1:0] ResetValue='0,
 parameter bit EnableAlertTriggerSVA=0)(input clk_i,rst_ni,
 input StateEnumT state_i, output StateEnumT state_o);
 always_ff @(posedge clk_i or negedge rst_ni)
   if (!rst_ni) state_o <= StateEnumT'(ResetValue); else state_o <= state_i;
endmodule
