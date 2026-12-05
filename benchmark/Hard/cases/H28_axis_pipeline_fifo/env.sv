`timescale 1ns/1ps
module pipeline_progress #(parameter int Width=16, IdBits=3)(input logic clk, rst,
    s_axis_tvalid, s_axis_tready, s_axis_tlast, m_axis_tvalid, m_axis_tready, m_axis_tlast,
    input logic [Width-1:0] s_axis_tdata, m_axis_tdata,
    input logic [IdBits-1:0] s_axis_tid, m_axis_tid);
  sink_fair: assume property (@(posedge clk) disable iff (rst) s_eventually m_axis_tready);
  tagged_tail_drains: assert property (@(posedge clk) disable iff (rst)
      s_axis_tvalid && s_axis_tready && s_axis_tlast && s_axis_tid == 1 && s_axis_tdata == '1 |=>
          s_eventually (m_axis_tvalid && m_axis_tready && m_axis_tlast && m_axis_tid == 1 && m_axis_tdata == '1));
endmodule
bind axis_pipeline_fifo pipeline_progress #(.Width(DATA_WIDTH), .IdBits(ID_WIDTH)) progress (.*);
