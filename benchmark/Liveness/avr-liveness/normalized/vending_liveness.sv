module vigil_avr_vending_liveness_checker (
    input logic       clock,
    input logic [1:0] state,
    input logic [3:0] total,
    input logic [3:0] t5
);
  localparam logic [1:0] CHANGE = 2'd1;
  localparam logic [1:0] BEVERAGE = 2'd3;

  BeverageEventually_A: assert property (@(posedge clock)
      state == CHANGE && !(total == 4'd6 && t5 == 4'd0)
      |-> s_eventually state == BEVERAGE);
endmodule

bind main vigil_avr_vending_liveness_checker i_vigil_liveness (
    .clock(clock),
    .state(v.state),
    .total(v.total),
    .t5(v.t5)
);
