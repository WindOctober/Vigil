// Finite non-vacuity witness only; not a design source or a proof premise.
`timescale 1ns/1ps
module witness;
  initial #50000 $fatal(1, "timeout: trigger or response missing");
  bit clk, rst = 1;
  always #5 clk = !clk;
  task automatic start;
    @(posedge clk); @(negedge clk); #1; rst = 0;
  endtask
  bit send, drain, last; logic can_send, present, out_last;
  logic [15:0] data, out_data; logic [2:0] id, out_id;
  axis_pipeline_fifo #(.LENGTH(5), .DATA_WIDTH(16), .ID_ENABLE(1), .ID_WIDTH(3)) dut (
      .clk,.rst,.s_axis_tvalid(send),.s_axis_tready(can_send),.s_axis_tdata(data),.s_axis_tid(id),
      .s_axis_tkeep(2'b11),.s_axis_tlast(last),.s_axis_tdest('0),.s_axis_tuser('0),
      .m_axis_tready(drain),.m_axis_tvalid(present),.m_axis_tdata(out_data),.m_axis_tid(out_id),
      .m_axis_tlast(out_last),.m_axis_tkeep(),.m_axis_tdest(),.m_axis_tuser());
  initial begin
    start(); send=1; id=1; data=16'h1234;
    do @(posedge clk); while (!can_send);
    @(negedge clk); #1; data='1; last=1;
    do @(posedge clk); while (!can_send);
    $display("accepted tagged tail %0t", $time);
    @(negedge clk); #1; send=0;
    repeat (12) @(negedge clk); #1; drain=1;
    do @(posedge clk); while (!present || !out_last);
    if (out_id!=1 || out_data!='1) $fatal(1,"wrong tagged tail");
    $display("drained tagged tail %0t", $time); $finish;
  end
endmodule
