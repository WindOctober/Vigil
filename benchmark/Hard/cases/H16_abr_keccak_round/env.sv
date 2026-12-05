// Source bindings and property: fv_abr_keccak_round_{binding,top}.sv.
module phase_monitor(input logic clk, rst, phase1_state, rnd);
default clocking default_clk @(posedge clk); endclocking
property fsm_phase1_eventually_left_p;
  phase1_state
|->
  s_eventually(!phase1_state);
endproperty
assert_keccak_round_phase1_eventually_left: assert property (disable iff(rst) fsm_phase1_eventually_left_p);
  // Recurring external entropy, not a bound on the time spent in Phase1.
  entropy_returns: assume property (@(posedge clk) s_eventually rnd);
endmodule
bind abr_keccak_round phase_monitor m(.clk(clk_i), .rst(!rst_b || zeroize),
    .phase1_state(keccak_st == abr_sha3_pkg::KeccakStPhase1), .rnd(rand_early_i || rand_valid_i));
