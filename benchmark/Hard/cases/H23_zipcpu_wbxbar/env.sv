module wishbone_monitor #(parameter int M=4, S=2, A=32, D=32)(input logic i_clk, i_reset,
    input logic [M-1:0] i_mcyc, i_mstb, i_mwe, input logic [M*A-1:0] i_maddr,
    input logic [M*D-1:0] i_mdata, input logic [M*D/8-1:0] i_msel, input logic [S-1:0] o_scyc, o_sstb, i_sstall, i_serr, i_sack,
    input logic req30, gnt30);
  // Legal pipelined Wishbone read streams: each master can stay idle or start
  // arbitrarily late. Once started it issues one identical read per acceptance.
  idle_reset: assume property (@(posedge i_clk) i_reset |-> i_mcyc == 0 && i_mstb == 0);
  reads: assume property (@(posedge i_clk) disable iff (i_reset)
      i_mcyc == i_mstb && i_mwe == 0 && i_maddr == 0 && i_mdata == 0 && i_msel == '1);
  for (genvar i=0; i<M; i++) begin : reader
    stream: assume property (@(posedge i_clk) disable iff (i_reset) i_mcyc[i] |=> i_mcyc[i]);
  end
  // No slave backpressure/error; exactly one registered ACK per accepted beat.
  logic [S-1:0] response;
  always_ff @(posedge i_clk) response <= i_reset ? '0 : o_scyc & o_sstb;
  slave: assume property (@(posedge i_clk) i_sstall == 0 && i_serr == 0 && i_sack == response);
  no_starve_30: assert property (@(posedge i_clk) disable iff (i_reset)
      req30 |-> s_eventually (gnt30 || !req30));
endmodule
bind wbxbar wishbone_monitor #(.M(NM),.S(NS),.A(AW),.D(DW)) m(
    .req30(request[3][0]), .gnt30(grant[3][0]), .*);
