`include "hpdcache_typedef.svh"
package types; import hpdcache_pkg::*;
    localparam hpdcache_user_cfg_t UserCfg = '{
        nRequesters: (4'b1 << 3),
        paWidth: 56,
        wordWidth: 64,
        sets: 128,
        ways: 4,
        clWords: 4,
        reqWords: 1,
        reqTransIdWidth: 6,
        reqSrcIdWidth: 3,
        victimSel: HPDCACHE_VICTIM_PLRU,
        dataWaysPerRamWord: 2,
        dataSetsPerRam: 128,
        accessWords: 4,
        mshrSets: 1,
        mshrWays: 8,
        mshrWaysPerRamWord: 8,
        mshrSetsPerRam: 1,
        mshrRamByteEnable: 1,
        mshrUseRegbank: 1,
        cbufEntries: 4,
        refillCoreRspFeedthrough: 1,
        refillFifoDepth: 2,
        wbufDirEntries: 8,
        wbufDataEntries: 8,
        wbufWords: 2,
        wbufTimecntWidth: 3,
        rtabEntries: 4,
        flushEntries: 4,
        flushFifoDepth: 2,
        memAddrWidth: 64,
        memIdWidth: 4,
        memDataWidth: 64,
        wtEn: 1,
        wbEn: 1,
        lowLatency: 1,
        eccEn: 1,
        eccScrubberEn: 1
    };
localparam hpdcache_cfg_t Cfg = hpdcacheBuildConfig(UserCfg);
typedef logic unsigned [Cfg.u.wbufTimecntWidth-1:0] wbuf_timecnt_t;
//      Request Interface Definitions
    //      {{{
    typedef logic [Cfg.tagWidth-1:0] hpdcache_tag_t;
typedef logic [Cfg.u.wordWidth-1:0] hpdcache_data_word_t;
typedef logic [Cfg.u.wordWidth/8-1:0] hpdcache_data_be_t;
typedef logic [Cfg.reqOffsetWidth-1:0] hpdcache_req_offset_t;
typedef logic [Cfg.u.reqWords-1:0][Cfg.u.wordWidth-1:0] hpdcache_req_data_t;
typedef logic [Cfg.u.reqWords-1:0][Cfg.u.wordWidth/8-1:0] hpdcache_req_be_t;
typedef logic [Cfg.u.reqSrcIdWidth-1:0] hpdcache_req_sid_t;
typedef logic [Cfg.u.reqTransIdWidth-1:0] hpdcache_req_tid_t;
typedef `HPDCACHE_DECL_REQ_T(
                    hpdcache_req_offset_t,
                    hpdcache_req_data_t,
                    hpdcache_req_be_t,
                    hpdcache_req_sid_t,
                    hpdcache_req_tid_t,
                    hpdcache_tag_t) hpdcache_req_t;
typedef `HPDCACHE_DECL_RSP_T(
                    hpdcache_req_data_t,
                    hpdcache_req_sid_t,
                    hpdcache_req_tid_t) hpdcache_rsp_t;
//      }}}

    typedef logic [Cfg.u.memAddrWidth-1:0] hpdcache_mem_addr_t;
typedef logic [Cfg.u.memIdWidth-1:0] hpdcache_mem_id_t;
typedef logic [Cfg.u.memDataWidth-1:0] hpdcache_mem_data_t;
typedef logic [Cfg.u.memDataWidth/8-1:0] hpdcache_mem_be_t;
typedef logic [Cfg.nlineWidth-1:0] hpdcache_nline_t;
    typedef logic [Cfg.setWidth-1:0] hpdcache_set_t;
    typedef logic [Cfg.clOffsetWidth-1:0] hpdcache_offset_t;
    typedef logic unsigned [Cfg.clWordIdxWidth-1:0] hpdcache_word_t;
    typedef logic unsigned [Cfg.u.ways-1:0] hpdcache_way_vector_t;
    typedef logic unsigned [Cfg.wayIndexWidth-1:0] hpdcache_way_t;

    //  Cache Directory entry definition
    //  {{{
    typedef struct packed {
        //  Cacheline state
        //  Encoding: {valid, wb, dirty, fetch}
        //            {0,X,X,0}: Invalid
        //            {0,X,X,1}: Invalid and Fetching
        //            {1,X,X,1}: Valid and Fetching (cacheline being replaced is accessible)
        //            {1,0,0,0}: Write-through
        //            {1,1,0,0}: Write-back (clean)
        //            {1,1,1,0}: Write-back (dirty)
        //  {{{
        logic valid; //  valid cacheline
        logic wback; //  cacheline in write-back mode
        logic dirty; //  cacheline is locally modified (memory is obsolete)
        logic fetch; //  cacheline is reserved for a new cacheline being fetched
        //  }}}

        //  Cacheline address tag
        //  {{{
        hpdcache_tag_t tag;
        //  }}}
    } hpdcache_dir_entry_t;
typedef logic [Cfg.u.accessWords-1:0][Cfg.u.wordWidth-1:0] hpdcache_access_data_t;
`HPDCACHE_TYPEDEF_MEM_REQ_T(hpdcache_mem_req_t,hpdcache_mem_addr_t,hpdcache_mem_id_t);
`HPDCACHE_TYPEDEF_MEM_RESP_R_T(hpdcache_mem_resp_r_t,hpdcache_mem_id_t,hpdcache_mem_data_t);

typedef hpdcache_access_data_t hpdcache_refill_data_t;
endpackage
