module reset_ctrlr_case #(parameter int unsigned SyncStages = 2, parameter bit ClearOnAsyncReset = 0)(
    input logic a_clk_i, a_rst_ni, start_i, b_clk_i, b_rst_ni);
  // One optional A-initiated test per POR. The stimulus never observes completion.
  logic launched, a_clear_i, a_clear_o, a_isolate_o, b_clear_o, b_isolate_o;
  logic a_clear_ack_q, a_isolate_ack_q, b_clear_ack_q, b_isolate_ack_q;
  assign a_clear_i = start_i && !launched;
  always_ff @(posedge a_clk_i or negedge a_rst_ni)
    if (!a_rst_ni) launched <= 0; else if (a_clear_i) launched <= 1;
  cc_cdc_reset_ctrlr #(.SyncStages(SyncStages), .ClearOnAsyncReset(ClearOnAsyncReset)) dut (
      .a_clk_i, .a_rst_ni, .a_clear_i, .a_clear_o, .a_isolate_o,
      .a_clear_ack_i(a_clear_ack_q), .a_isolate_ack_i(a_isolate_ack_q),
      .b_clk_i, .b_rst_ni, .b_clear_i(1'b0), .b_clear_o, .b_isolate_o,
      .b_clear_ack_i(b_clear_ack_q), .b_isolate_ack_i(b_isolate_ack_q));
  // Local acknowledgement for side A: the connected CDC side reports
  // isolate and clear completion one A-clock cycle after the request.
  always_ff @(posedge a_clk_i, negedge a_rst_ni) begin
    if (!a_rst_ni) begin
      a_isolate_ack_q <= 1'b0;
      a_clear_ack_q   <= 1'b0;
    end else begin
      a_isolate_ack_q <= a_isolate_o;
      a_clear_ack_q   <= a_clear_o;
    end
  end

  // Local acknowledgement for side B mirrors side A, but is sampled on the
  // independent B clock to preserve the two-domain composition.
  always_ff @(posedge b_clk_i, negedge b_rst_ni) begin
    if (!b_rst_ni) begin
      b_isolate_ack_q <= 1'b0;
      b_clear_ack_q   <= 1'b0;
    end else begin
      b_isolate_ack_q <= b_isolate_o;
      b_clear_ack_q   <= b_clear_o;
    end
  end

  // Record asynchronous reassertion, including pulses wholly between sampling edges.
  // The startup sequence supplies exactly one falling POR edge. Clock progress
  // makes a second falling edge observable even if reset is already released.
  bit used_a_rst_ni = 0, repeated_a_rst_ni = 0;
  always_ff @(negedge a_rst_ni) begin
    repeated_a_rst_ni <= used_a_rst_ni;
    used_a_rst_ni <= 1'b1;
  end
  epoch_a_rst_ni: assume property (@(posedge a_clk_i) a_rst_ni && !repeated_a_rst_ni);
  // Record asynchronous reassertion, including pulses wholly between sampling edges.
  // The startup sequence supplies exactly one falling POR edge. Clock progress
  // makes a second falling edge observable even if reset is already released.
  bit used_b_rst_ni = 0, repeated_b_rst_ni = 0;
  always_ff @(negedge b_rst_ni) begin
    repeated_b_rst_ni <= used_b_rst_ni;
    used_b_rst_ni <= 1'b1;
  end
  epoch_b_rst_ni: assume property (@(posedge b_clk_i) b_rst_ni && !repeated_b_rst_ni);
  clear_then_resume: assert property (@(posedge a_clk_i) disable iff (!a_rst_ni)
      a_clear_i |=> s_eventually (a_clear_o and s_eventually !a_isolate_o));
endmodule
