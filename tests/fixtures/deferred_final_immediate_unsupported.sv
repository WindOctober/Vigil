module deferred_final_immediate_unsupported (
  input logic data_i
);
  initial begin : p_scheduled_immediate
    Deferred_A: assert #0 (data_i);
    Final_A: assert final (data_i);
  end
endmodule
