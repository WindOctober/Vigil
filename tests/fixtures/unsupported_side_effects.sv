module unsupported_side_effects (
  input  logic       clk_i,
  input  logic       data_i,
  output logic       delayed_o,
  output logic       called_o,
  output logic       nested_o,
  output logic       nested_inner_o,
  output logic       predicate_o,
  output logic       static_o,
  output logic [3:0] count_q
);
  task automatic copy_to_output(output logic destination, input logic source);
    destination = source;
  endtask

  // A continuous-assignment delay changes observable propagation time.
  assign #1 delayed_o = data_i;

  // Output-argument copy-back and increment are both side effects that need
  // explicit lowering; v0.1 must reject rather than silently erase them.
  always_comb begin
    copy_to_output(called_o, data_i);
  end


  // Nested assignments and predicate increments are legal ordered side
  // effects. The v0.1 subset reports them explicitly and fails closed.
  always_comb begin
    nested_o = (nested_inner_o = data_i);
  end

  always_comb begin
    automatic logic predicate = data_i;
    if (predicate++)
      predicate_o = 1'b1;
    else
      predicate_o = 1'b0;
  end


  always_comb begin : p_static_initializer
    static logic static_local = data_i;
    static_o = static_local;
  end

  always_ff @(posedge clk_i) begin
    count_q++;
  end
endmodule
