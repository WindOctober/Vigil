// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// ABR_SHA3 padding logic

`include "abr_prim_assert.sv"

module pad_choices
  import abr_sha3_pkg::*;
#(
  parameter int Width = 1600, // b= {25, 50, 100, 200, 400, 800, 1600}
  parameter bit EnMasking = 0,
  localparam int Share = (EnMasking) ? 2 : 1
) (
  input logic clk_i,
  input logic rst_b,
  input logic zeroize,

  // Message interface (FIFO)
  input logic                      msg_valid_i,
  input logic       [MsgWidth-1:0] msg_data_i [Share],
  input logic       [MsgStrbW-1:0] msg_strb_i,         // one strobe for shares
  output logic                     msg_ready_o,

  // output to keccak_round: message path
  output logic [Width-1:0]        keccak_data_o [Share],
  input  logic                    keccak_ready_i,

  // keccak_round control and status
  // `run` initiates the keccak_round to process full keccak_f (24rounds).
  // `complete` is an input from keccak round showing the current keccak_f is
  // completed.
  output logic keccak_run_o,
  input logic keccak_complete_i,

  // configurations
  input sha3_mode_e       mode_i,
  input keccak_strength_e strength_i,

  // control signal
  // start_i is a pulse signal triggers the padding logic (and the rest of SHA)
  // to accept the incoming messages. 
  input logic start_i,
  // indicates that the operation is to be masked
  input logic masked_i,
  // process_i is a pulse signal triggers the pad logic to stop receiving the
  // message from MSG_FIFO and pad the trailing bits specified in the SHA3
  // standard. Look at `funcpad` signal for the values.
  input logic process_i,

  // Indication of the Keccak Sponge Absorbing is complete, it is time for SW to
  // control the Keccak-round if it needs more digest
  output abr_prim_mubi_pkg::mubi4_t absorbed_o,

  // Indication that there was a fault in the sparse encoding
  output logic sparse_fsm_error_o,

  // Indication that there was a fault in the counter
  output logic msg_count_error_o
, input logic pick, input bit [Width-1:0] chosen, input logic [$clog2(Width)-1:0] idx
);
 abr_sha3pad #(.Width(Width),.EnMasking(EnMasking)) dut(.*);
 assign dut.fv_abr_sha3pad_i.fv_keccak_data_sb.fv_scoreboard_tracking_i.fv_arbit_window = pick;
 assign dut.fv_abr_sha3pad_i.fv_keccak_data_sb.fv_scoreboard_tracking_i.fv_symbolic_data = chosen;
 assign dut.fv_abr_sha3pad_i.fv_keccak_data_sb.fv_scoreboard_properties_i.fv_idx = idx;
endmodule
