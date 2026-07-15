module dynamic_select_prior_write_unsupported (
  input  logic       x0_i,
  input  logic       x_i,
  input  logic       z_i,
  input  logic       index_i,
  output logic       observed_o
);
  logic [1:0] value;

  always_comb begin : p_dynamic_may_write
    value[0] = x0_i;
    value[index_i] = x_i;
    observed_o = value[1];
    Observe_M: assume (value[1]);
    value[1] = z_i;
  end
endmodule
