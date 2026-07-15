module nested_explicit_cast_port_sink (
  input  logic [31:0] value_i,
  output logic        observed_o
);
  always_comb observed_o = value_i[0];
endmodule

module nested_explicit_casts_unsupported (
  input  logic clk_i,
  input  logic rst_ni,
  input  logic gate_i,
  input  logic data_i,
  input  logic [63:0] wide_i,
  output logic continuous_o,
  output logic declaration_continuous_o,
  output logic initializer_o,
  output logic guarded_o,
  output logic [1:0] selected_o,
  output logic port_o,
  output logic event_q
);
  assign continuous_o = int'(real'(data_i));
  wire declaration_continuous_w = int'((real'(data_i)));
  assign declaration_continuous_o = declaration_continuous_w;

  default clocking cb @(posedge clk_i iff int'(real'(gate_i)));
  endclocking
  default disable iff (int'(real'(rst_ni)));

  always_comb begin : p_values
    automatic logic [31:0] local_v = int'(real'(data_i));
    initializer_o = local_v[0];

    if (int'(real'(data_i)))
      guarded_o = data_i;
    else
      guarded_o = !data_i;

    selected_o = 2'b00;
    selected_o[int'(real'(data_i))] = data_i;
  end

  nested_explicit_cast_port_sink u_sink (
    .value_i(int'(real'(data_i))),
    .observed_o(port_o)
  );

  always_ff @(posedge clk_i iff int'(real'(gate_i))) begin : p_event
    event_q <= data_i;
  end

  initial begin : p_initial
    LossyRoundTrip_M: assume (
      int'(real'(data_i)) && (longint'(real'(wide_i)) == wide_i)
    );
  end

  NestedProperty_A: assert property (
    @(posedge clk_i iff int'(real'(gate_i)))
      disable iff (int'(real'(rst_ni))) int'(real'(data_i))
  );

  DefaultNestedProperty_A: assert property (int'(real'(data_i)));
endmodule
