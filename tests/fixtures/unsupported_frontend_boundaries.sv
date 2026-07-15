package unsupported_frontend_pkg;
  int shared_queue[$];
endpackage

module unsupported_frontend_boundaries (
  input  wire a_i,
  input  wire b_i,
  output wire primitive_o,
  output wire resolved_o
);
  and u_and (primitive_o, a_i, b_i);
  wand resolved_net;
  assign resolved_net = a_i;
  assign resolved_net = b_i;
  assign resolved_o = resolved_net;

  wire alias_left;
  wire alias_right;
  alias alias_left = alias_right;
endmodule
