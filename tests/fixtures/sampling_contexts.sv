module sampling_contexts(input logic clk, other_clk, rst_n, a, input logic [3:0] data);
  logic unclocked_sample;
  logic [3:0] observed;
  initial unclocked_sample = $sampled(a);

  Body_A: assert property (@(posedge clk) disable iff (!rst_n)
    a |=> $past(a))
    $info("pass", $past(a));
    else begin : failure
      automatic logic previous = $past(a, 1, , @(posedge clk));
      if ($rose(a)) begin
        observed[$past(data[1:0])] = $sampled(a);
        $error("failure", a, $sampled(a), $past(a), $rose(a), $fell(a),
               $stable(a), $changed(a), $past(a, 1, , @(negedge other_clk)));
      end
    end

  Disable_A: assert property (@(posedge clk)
    disable iff ($rose(rst_n, @(negedge other_clk)) || $sampled(!rst_n)) a);
  Clock_A: assert property (@(posedge clk iff $rose(a, @(negedge other_clk))) a);

  initial begin
    expect (@(posedge clk) a)
      $info("expect pass", $past(a));
    else $error("expect fail", $sampled(a), $past(a));
  end
endmodule
