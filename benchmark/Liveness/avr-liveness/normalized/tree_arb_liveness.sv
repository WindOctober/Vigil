module vigil_avr_tree_arb_liveness_checker (
    input logic       clk,
    input logic [7:0] choice,
    input logic [1:0] state0,
    input logic [1:0] state1,
    input logic [1:0] state2,
    input logic [1:0] state3,
    input logic [1:0] state4,
    input logic [1:0] state5,
    input logic [1:0] state6,
    input logic [1:0] state7
);
  localparam logic [1:0] REQUESTING = 2'd1;
  localparam logic [1:0] LOCKING = 2'd2;

  // The upstream source says starvation freedom needs fairness but does not
  // encode it. These assumptions require a lock holder to be released.
  FairRelease0_M: assume property (@(posedge clk)
      state0 == LOCKING |-> s_eventually choice[0]);
  FairRelease1_M: assume property (@(posedge clk)
      state1 == LOCKING |-> s_eventually choice[1]);
  FairRelease2_M: assume property (@(posedge clk)
      state2 == LOCKING |-> s_eventually choice[2]);
  FairRelease3_M: assume property (@(posedge clk)
      state3 == LOCKING |-> s_eventually choice[3]);
  FairRelease4_M: assume property (@(posedge clk)
      state4 == LOCKING |-> s_eventually choice[4]);
  FairRelease5_M: assume property (@(posedge clk)
      state5 == LOCKING |-> s_eventually choice[5]);
  FairRelease6_M: assume property (@(posedge clk)
      state6 == LOCKING |-> s_eventually choice[6]);
  FairRelease7_M: assume property (@(posedge clk)
      state7 == LOCKING |-> s_eventually choice[7]);

  NoStarvation0_A: assert property (@(posedge clk)
      state0 == REQUESTING |-> s_eventually state0 == LOCKING);
  NoStarvation1_A: assert property (@(posedge clk)
      state1 == REQUESTING |-> s_eventually state1 == LOCKING);
  NoStarvation2_A: assert property (@(posedge clk)
      state2 == REQUESTING |-> s_eventually state2 == LOCKING);
  NoStarvation3_A: assert property (@(posedge clk)
      state3 == REQUESTING |-> s_eventually state3 == LOCKING);
  NoStarvation4_A: assert property (@(posedge clk)
      state4 == REQUESTING |-> s_eventually state4 == LOCKING);
  NoStarvation5_A: assert property (@(posedge clk)
      state5 == REQUESTING |-> s_eventually state5 == LOCKING);
  NoStarvation6_A: assert property (@(posedge clk)
      state6 == REQUESTING |-> s_eventually state6 == LOCKING);
  NoStarvation7_A: assert property (@(posedge clk)
      state7 == REQUESTING |-> s_eventually state7 == LOCKING);
endmodule

bind main vigil_avr_tree_arb_liveness_checker i_vigil_liveness (
    .clk(clk),
    .choice(choice),
    .state0(P0_state),
    .state1(P1_state),
    .state2(P2_state),
    .state3(P3_state),
    .state4(P4_state),
    .state5(P5_state),
    .state6(P6_state),
    .state7(P7_state)
);
