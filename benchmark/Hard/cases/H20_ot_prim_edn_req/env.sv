module edn_monitor(input logic clk_i, rst_ni, clk_edn_i, rst_edn_ni, req_i, ack_o,
    input edn_pkg::edn_req_t edn_o, input edn_pkg::edn_rsp_t edn_i);
  // Record asynchronous reassertion, including pulses wholly between sampling edges.
  // The startup sequence supplies exactly one falling POR edge. Clock progress
  // makes a second falling edge observable even if reset is already released.
  bit used_rst_ni = 0, repeated_rst_ni = 0;
  always_ff @(negedge rst_ni) begin
    repeated_rst_ni <= used_rst_ni;
    used_rst_ni <= 1'b1;
  end
  epoch_rst_ni: assume property (@(posedge clk_i) rst_ni && !repeated_rst_ni);
  // Record asynchronous reassertion, including pulses wholly between sampling edges.
  // The startup sequence supplies exactly one falling POR edge. Clock progress
  // makes a second falling edge observable even if reset is already released.
  bit used_rst_edn_ni = 0, repeated_rst_edn_ni = 0;
  always_ff @(negedge rst_edn_ni) begin
    repeated_rst_edn_ni <= used_rst_edn_ni;
    used_rst_edn_ni <= 1'b1;
  end
  epoch_rst_edn_ni: assume property (@(posedge clk_edn_i) rst_edn_ni && !repeated_rst_edn_ni);
  hold_request: assume property (@(posedge clk_i) disable iff (!rst_ni)
      req_i && !ack_o |=> req_i);
  // EDN owes service only for a real remote request, not local packer progress.
  edn_service: assume property (@(posedge clk_edn_i) disable iff (!rst_edn_ni)
      edn_o.edn_req |-> s_eventually (edn_o.edn_req && edn_i.edn_ack));
  no_stray_ack: assume property (@(posedge clk_edn_i) disable iff (!rst_edn_ni)
      edn_i.edn_ack |-> edn_o.edn_req);
  // DST-to-SRC data bypasses a holding register. Change the response only
  // for a new remote request, not between its ACK and the next request.
  hold_response: assume property (@(posedge clk_edn_i) disable iff (!rst_edn_ni)
      !edn_o.edn_req |-> $stable({edn_i.edn_bus, edn_i.edn_fips}));
  entropy_request_completes: assert property (@(posedge clk_i) disable iff (!rst_ni)
      req_i |-> s_eventually ack_o);
endmodule
bind prim_edn_req edn_monitor m(.*);
