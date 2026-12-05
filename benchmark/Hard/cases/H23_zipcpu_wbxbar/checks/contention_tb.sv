module tb;
  bit clk, rst=1; always #5 clk=!clk;
  wire [1:0] scyc,sstb; wire [3:0] mack, stall; logic [1:0] sack=0;
  wire [3:0] readers=rst ? 4'b0000 : 4'b1001;
  wbxbar #(.NM(4),.NS(2),.LGMAXBURST(4),.OPT_TIMEOUT(0),.OPT_STARVATION_TIMEOUT(0)) dut(.i_clk(clk),.i_reset(rst),.i_mcyc(readers),.i_mstb(readers),.i_mwe('0),.i_maddr('0),.i_mdata('0),.i_msel('1),.i_sstall('0),.i_serr('0),.i_sdata('0),.i_sack(sack),.o_scyc(scyc),.o_sstb(sstb),.o_mack(mack),.o_mstall(stall),.o_mdata(),.o_merr(),.o_swe(),.o_saddr(),.o_sdata(),.o_ssel());
  always_ff @(posedge clk) sack<=rst ? 0 : scyc & sstb;
  initial begin repeat(3) @(negedge clk); rst=0;
    for (int i=0;i<512;i++) begin @(negedge clk); $display("TRACE %d %b %b %h %h %h %h %h", i,dut.request[3][0],dut.grant[3][0],mack,stall,scyc,sstb,sack);end
    $finish;
  end
endmodule
