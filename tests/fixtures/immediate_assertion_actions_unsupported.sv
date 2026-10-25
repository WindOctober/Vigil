module immediate_assertion_actions_unsupported;
  parameter int WIDTH = 4;

  initial begin : p_assertions
    assert (WIDTH > 0)
      else begin
        $error("WIDTH must be positive");
        $stop();
      end
  end
endmodule
