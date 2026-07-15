module net_event_boundaries_unsupported (
  input logic clk_i,
  input logic a_i,
  input logic b_i
);
  wire [3:0] overlap_w;
  assign overlap_w[3:1] = {3{a_i}};
  assign overlap_w[2:0] = {3{b_i}};

  wire [3:0] disjoint_w;
  assign disjoint_w[3:2] = {2{a_i}};
  assign disjoint_w[1:0] = {2{b_i}};

  wire #1 delayed_net;
  assign delayed_net = a_i;

  trireg (small) charge_net;
  assign charge_net = a_i;

  wire (strong1, pull0) declaration_strength_net = a_i;
  wire continuous_strength_net;
  assign (strong1, pull0) continuous_strength_net = b_i;

  logic q;
  always @(posedge clk_i iff ($urandom())) begin
    q <= a_i;
  end
endmodule
