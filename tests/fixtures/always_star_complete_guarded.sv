module always_star_complete_guarded (
  input  logic select_i,
  input  logic enable_i,
  input  logic [1:0] index_i,
  input  logic left_i,
  input  logic right_i,
  output logic selected_o,
  output logic defaulted_o,
  output logic [3:0] indexed_o
);
  always @* begin : p_if_else
    if (select_i)
      selected_o = left_i;
    else
      selected_o = right_i;
  end

  always @* begin : p_default_then_override
    defaulted_o = left_i;
    if (enable_i)
      defaulted_o = right_i;
  end

  always @* begin : p_whole_before_dynamic
    indexed_o = '0;
    indexed_o[index_i] = right_i;
  end
endmodule
