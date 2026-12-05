`include "axi/typedef.svh"
package types;
localparam axi_pkg::xbar_cfg_t cfg='{NoSlvPorts:3,NoMstPorts:2,MaxMstTrans:4,MaxSlvTrans:4,FallThrough:0,LatencyMode:axi_pkg::NO_LATENCY,PipelineStages:0,AxiIdWidthSlvPorts:2,AxiIdUsedSlvPorts:2,UniqueIds:0,AxiAddrWidth:32,AxiDataWidth:64,NoAddrRules:2};
typedef logic [31:0] addr_t; typedef logic [63:0] data_t; typedef logic [7:0] strb_t; typedef logic user_t;typedef logic [1:0] sid; typedef logic [3:0] mid;
`AXI_TYPEDEF_ALL(s,addr_t,sid,data_t,strb_t,user_t)
`AXI_TYPEDEF_ALL(m,addr_t,mid,data_t,strb_t,user_t)
endpackage
