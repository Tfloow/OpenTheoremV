module CLZ(
  input  [23:0] io_in, // @[src/main/scala/fudian/utils/CLZ.scala 12:14]
  output [4:0]  io_out // @[src/main/scala/fudian/utils/CLZ.scala 12:14]
);
  wire [4:0] _io_out_T_24 = io_in[1] ? 5'h16 : 5'h17; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_25 = io_in[2] ? 5'h15 : _io_out_T_24; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_26 = io_in[3] ? 5'h14 : _io_out_T_25; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_27 = io_in[4] ? 5'h13 : _io_out_T_26; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_28 = io_in[5] ? 5'h12 : _io_out_T_27; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_29 = io_in[6] ? 5'h11 : _io_out_T_28; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_30 = io_in[7] ? 5'h10 : _io_out_T_29; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_31 = io_in[8] ? 5'hf : _io_out_T_30; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_32 = io_in[9] ? 5'he : _io_out_T_31; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_33 = io_in[10] ? 5'hd : _io_out_T_32; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_34 = io_in[11] ? 5'hc : _io_out_T_33; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_35 = io_in[12] ? 5'hb : _io_out_T_34; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_36 = io_in[13] ? 5'ha : _io_out_T_35; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_37 = io_in[14] ? 5'h9 : _io_out_T_36; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_38 = io_in[15] ? 5'h8 : _io_out_T_37; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_39 = io_in[16] ? 5'h7 : _io_out_T_38; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_40 = io_in[17] ? 5'h6 : _io_out_T_39; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_41 = io_in[18] ? 5'h5 : _io_out_T_40; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_42 = io_in[19] ? 5'h4 : _io_out_T_41; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_43 = io_in[20] ? 5'h3 : _io_out_T_42; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_44 = io_in[21] ? 5'h2 : _io_out_T_43; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  wire [4:0] _io_out_T_45 = io_in[22] ? 5'h1 : _io_out_T_44; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
  assign io_out = io_in[23] ? 5'h0 : _io_out_T_45; // @[src/main/scala/chisel3/util/Mux.scala 50:70]
endmodule
module CSA3_2(
  input  [9:0] io_in_0, // @[src/main/scala/fudian/FDIV.scala 669:14]
  input  [9:0] io_in_1, // @[src/main/scala/fudian/FDIV.scala 669:14]
  input  [9:0] io_in_2, // @[src/main/scala/fudian/FDIV.scala 669:14]
  output [9:0] io_out_0, // @[src/main/scala/fudian/FDIV.scala 669:14]
  output [9:0] io_out_1 // @[src/main/scala/fudian/FDIV.scala 669:14]
);
  wire  a = io_in_0[0]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b = io_in_1[0]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin = io_in_2[0]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b = a ^ b; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b = a & b; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum = a_xor_b ^ cin; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout = a_and_b | a_xor_b & cin; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_0 = {cout,sum}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_1 = io_in_0[1]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_1 = io_in_1[1]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_1 = io_in_2[1]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_1 = a_1 ^ b_1; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_1 = a_1 & b_1; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_1 = a_xor_b_1 ^ cin_1; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_1 = a_and_b_1 | a_xor_b_1 & cin_1; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_1 = {cout_1,sum_1}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_2 = io_in_0[2]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_2 = io_in_1[2]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_2 = io_in_2[2]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_2 = a_2 ^ b_2; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_2 = a_2 & b_2; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_2 = a_xor_b_2 ^ cin_2; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_2 = a_and_b_2 | a_xor_b_2 & cin_2; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_2 = {cout_2,sum_2}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_3 = io_in_0[3]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_3 = io_in_1[3]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_3 = io_in_2[3]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_3 = a_3 ^ b_3; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_3 = a_3 & b_3; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_3 = a_xor_b_3 ^ cin_3; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_3 = a_and_b_3 | a_xor_b_3 & cin_3; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_3 = {cout_3,sum_3}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_4 = io_in_0[4]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_4 = io_in_1[4]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_4 = io_in_2[4]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_4 = a_4 ^ b_4; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_4 = a_4 & b_4; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_4 = a_xor_b_4 ^ cin_4; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_4 = a_and_b_4 | a_xor_b_4 & cin_4; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_4 = {cout_4,sum_4}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_5 = io_in_0[5]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_5 = io_in_1[5]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_5 = io_in_2[5]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_5 = a_5 ^ b_5; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_5 = a_5 & b_5; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_5 = a_xor_b_5 ^ cin_5; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_5 = a_and_b_5 | a_xor_b_5 & cin_5; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_5 = {cout_5,sum_5}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_6 = io_in_0[6]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_6 = io_in_1[6]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_6 = io_in_2[6]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_6 = a_6 ^ b_6; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_6 = a_6 & b_6; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_6 = a_xor_b_6 ^ cin_6; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_6 = a_and_b_6 | a_xor_b_6 & cin_6; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_6 = {cout_6,sum_6}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_7 = io_in_0[7]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_7 = io_in_1[7]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_7 = io_in_2[7]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_7 = a_7 ^ b_7; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_7 = a_7 & b_7; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_7 = a_xor_b_7 ^ cin_7; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_7 = a_and_b_7 | a_xor_b_7 & cin_7; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_7 = {cout_7,sum_7}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_8 = io_in_0[8]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_8 = io_in_1[8]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_8 = io_in_2[8]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_8 = a_8 ^ b_8; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_8 = a_8 & b_8; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_8 = a_xor_b_8 ^ cin_8; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_8 = a_and_b_8 | a_xor_b_8 & cin_8; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_8 = {cout_8,sum_8}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_9 = io_in_0[9]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_9 = io_in_1[9]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_9 = io_in_2[9]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_9 = a_9 ^ b_9; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_9 = a_9 & b_9; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_9 = a_xor_b_9 ^ cin_9; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_9 = a_and_b_9 | a_xor_b_9 & cin_9; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_9 = {cout_9,sum_9}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire [4:0] io_out_0_lo = {temp_4[0],temp_3[0],temp_2[0],temp_1[0],temp_0[0]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [4:0] io_out_0_hi = {temp_9[0],temp_8[0],temp_7[0],temp_6[0],temp_5[0]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [4:0] io_out_1_lo = {temp_4[1],temp_3[1],temp_2[1],temp_1[1],temp_0[1]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [4:0] io_out_1_hi = {temp_9[1],temp_8[1],temp_7[1],temp_6[1],temp_5[1]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  assign io_out_0 = {io_out_0_hi,io_out_0_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  assign io_out_1 = {io_out_1_hi,io_out_1_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
endmodule
module CSA3_2_4(
  input  [27:0] io_in_0, // @[src/main/scala/fudian/FDIV.scala 669:14]
  input  [27:0] io_in_1, // @[src/main/scala/fudian/FDIV.scala 669:14]
  input  [27:0] io_in_2, // @[src/main/scala/fudian/FDIV.scala 669:14]
  output [27:0] io_out_0, // @[src/main/scala/fudian/FDIV.scala 669:14]
  output [27:0] io_out_1 // @[src/main/scala/fudian/FDIV.scala 669:14]
);
  wire  a = io_in_0[0]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b = io_in_1[0]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin = io_in_2[0]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b = a ^ b; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b = a & b; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum = a_xor_b ^ cin; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout = a_and_b | a_xor_b & cin; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_0 = {cout,sum}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_1 = io_in_0[1]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_1 = io_in_1[1]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_1 = io_in_2[1]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_1 = a_1 ^ b_1; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_1 = a_1 & b_1; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_1 = a_xor_b_1 ^ cin_1; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_1 = a_and_b_1 | a_xor_b_1 & cin_1; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_1 = {cout_1,sum_1}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_2 = io_in_0[2]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_2 = io_in_1[2]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_2 = io_in_2[2]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_2 = a_2 ^ b_2; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_2 = a_2 & b_2; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_2 = a_xor_b_2 ^ cin_2; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_2 = a_and_b_2 | a_xor_b_2 & cin_2; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_2 = {cout_2,sum_2}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_3 = io_in_0[3]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_3 = io_in_1[3]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_3 = io_in_2[3]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_3 = a_3 ^ b_3; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_3 = a_3 & b_3; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_3 = a_xor_b_3 ^ cin_3; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_3 = a_and_b_3 | a_xor_b_3 & cin_3; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_3 = {cout_3,sum_3}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_4 = io_in_0[4]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_4 = io_in_1[4]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_4 = io_in_2[4]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_4 = a_4 ^ b_4; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_4 = a_4 & b_4; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_4 = a_xor_b_4 ^ cin_4; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_4 = a_and_b_4 | a_xor_b_4 & cin_4; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_4 = {cout_4,sum_4}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_5 = io_in_0[5]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_5 = io_in_1[5]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_5 = io_in_2[5]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_5 = a_5 ^ b_5; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_5 = a_5 & b_5; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_5 = a_xor_b_5 ^ cin_5; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_5 = a_and_b_5 | a_xor_b_5 & cin_5; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_5 = {cout_5,sum_5}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_6 = io_in_0[6]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_6 = io_in_1[6]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_6 = io_in_2[6]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_6 = a_6 ^ b_6; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_6 = a_6 & b_6; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_6 = a_xor_b_6 ^ cin_6; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_6 = a_and_b_6 | a_xor_b_6 & cin_6; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_6 = {cout_6,sum_6}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_7 = io_in_0[7]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_7 = io_in_1[7]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_7 = io_in_2[7]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_7 = a_7 ^ b_7; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_7 = a_7 & b_7; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_7 = a_xor_b_7 ^ cin_7; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_7 = a_and_b_7 | a_xor_b_7 & cin_7; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_7 = {cout_7,sum_7}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_8 = io_in_0[8]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_8 = io_in_1[8]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_8 = io_in_2[8]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_8 = a_8 ^ b_8; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_8 = a_8 & b_8; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_8 = a_xor_b_8 ^ cin_8; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_8 = a_and_b_8 | a_xor_b_8 & cin_8; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_8 = {cout_8,sum_8}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_9 = io_in_0[9]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_9 = io_in_1[9]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_9 = io_in_2[9]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_9 = a_9 ^ b_9; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_9 = a_9 & b_9; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_9 = a_xor_b_9 ^ cin_9; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_9 = a_and_b_9 | a_xor_b_9 & cin_9; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_9 = {cout_9,sum_9}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_10 = io_in_0[10]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_10 = io_in_1[10]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_10 = io_in_2[10]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_10 = a_10 ^ b_10; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_10 = a_10 & b_10; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_10 = a_xor_b_10 ^ cin_10; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_10 = a_and_b_10 | a_xor_b_10 & cin_10; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_10 = {cout_10,sum_10}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_11 = io_in_0[11]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_11 = io_in_1[11]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_11 = io_in_2[11]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_11 = a_11 ^ b_11; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_11 = a_11 & b_11; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_11 = a_xor_b_11 ^ cin_11; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_11 = a_and_b_11 | a_xor_b_11 & cin_11; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_11 = {cout_11,sum_11}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_12 = io_in_0[12]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_12 = io_in_1[12]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_12 = io_in_2[12]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_12 = a_12 ^ b_12; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_12 = a_12 & b_12; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_12 = a_xor_b_12 ^ cin_12; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_12 = a_and_b_12 | a_xor_b_12 & cin_12; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_12 = {cout_12,sum_12}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_13 = io_in_0[13]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_13 = io_in_1[13]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_13 = io_in_2[13]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_13 = a_13 ^ b_13; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_13 = a_13 & b_13; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_13 = a_xor_b_13 ^ cin_13; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_13 = a_and_b_13 | a_xor_b_13 & cin_13; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_13 = {cout_13,sum_13}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_14 = io_in_0[14]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_14 = io_in_1[14]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_14 = io_in_2[14]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_14 = a_14 ^ b_14; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_14 = a_14 & b_14; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_14 = a_xor_b_14 ^ cin_14; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_14 = a_and_b_14 | a_xor_b_14 & cin_14; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_14 = {cout_14,sum_14}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_15 = io_in_0[15]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_15 = io_in_1[15]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_15 = io_in_2[15]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_15 = a_15 ^ b_15; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_15 = a_15 & b_15; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_15 = a_xor_b_15 ^ cin_15; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_15 = a_and_b_15 | a_xor_b_15 & cin_15; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_15 = {cout_15,sum_15}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_16 = io_in_0[16]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_16 = io_in_1[16]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_16 = io_in_2[16]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_16 = a_16 ^ b_16; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_16 = a_16 & b_16; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_16 = a_xor_b_16 ^ cin_16; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_16 = a_and_b_16 | a_xor_b_16 & cin_16; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_16 = {cout_16,sum_16}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_17 = io_in_0[17]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_17 = io_in_1[17]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_17 = io_in_2[17]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_17 = a_17 ^ b_17; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_17 = a_17 & b_17; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_17 = a_xor_b_17 ^ cin_17; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_17 = a_and_b_17 | a_xor_b_17 & cin_17; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_17 = {cout_17,sum_17}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_18 = io_in_0[18]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_18 = io_in_1[18]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_18 = io_in_2[18]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_18 = a_18 ^ b_18; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_18 = a_18 & b_18; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_18 = a_xor_b_18 ^ cin_18; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_18 = a_and_b_18 | a_xor_b_18 & cin_18; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_18 = {cout_18,sum_18}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_19 = io_in_0[19]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_19 = io_in_1[19]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_19 = io_in_2[19]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_19 = a_19 ^ b_19; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_19 = a_19 & b_19; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_19 = a_xor_b_19 ^ cin_19; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_19 = a_and_b_19 | a_xor_b_19 & cin_19; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_19 = {cout_19,sum_19}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_20 = io_in_0[20]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_20 = io_in_1[20]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_20 = io_in_2[20]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_20 = a_20 ^ b_20; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_20 = a_20 & b_20; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_20 = a_xor_b_20 ^ cin_20; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_20 = a_and_b_20 | a_xor_b_20 & cin_20; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_20 = {cout_20,sum_20}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_21 = io_in_0[21]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_21 = io_in_1[21]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_21 = io_in_2[21]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_21 = a_21 ^ b_21; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_21 = a_21 & b_21; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_21 = a_xor_b_21 ^ cin_21; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_21 = a_and_b_21 | a_xor_b_21 & cin_21; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_21 = {cout_21,sum_21}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_22 = io_in_0[22]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_22 = io_in_1[22]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_22 = io_in_2[22]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_22 = a_22 ^ b_22; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_22 = a_22 & b_22; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_22 = a_xor_b_22 ^ cin_22; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_22 = a_and_b_22 | a_xor_b_22 & cin_22; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_22 = {cout_22,sum_22}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_23 = io_in_0[23]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_23 = io_in_1[23]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_23 = io_in_2[23]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_23 = a_23 ^ b_23; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_23 = a_23 & b_23; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_23 = a_xor_b_23 ^ cin_23; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_23 = a_and_b_23 | a_xor_b_23 & cin_23; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_23 = {cout_23,sum_23}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_24 = io_in_0[24]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_24 = io_in_1[24]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_24 = io_in_2[24]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_24 = a_24 ^ b_24; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_24 = a_24 & b_24; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_24 = a_xor_b_24 ^ cin_24; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_24 = a_and_b_24 | a_xor_b_24 & cin_24; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_24 = {cout_24,sum_24}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_25 = io_in_0[25]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_25 = io_in_1[25]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_25 = io_in_2[25]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_25 = a_25 ^ b_25; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_25 = a_25 & b_25; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_25 = a_xor_b_25 ^ cin_25; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_25 = a_and_b_25 | a_xor_b_25 & cin_25; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_25 = {cout_25,sum_25}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_26 = io_in_0[26]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_26 = io_in_1[26]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_26 = io_in_2[26]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_26 = a_26 ^ b_26; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_26 = a_26 & b_26; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_26 = a_xor_b_26 ^ cin_26; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_26 = a_and_b_26 | a_xor_b_26 & cin_26; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_26 = {cout_26,sum_26}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_27 = io_in_0[27]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_27 = io_in_1[27]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_27 = io_in_2[27]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_27 = a_27 ^ b_27; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_27 = a_27 & b_27; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_27 = a_xor_b_27 ^ cin_27; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_27 = a_and_b_27 | a_xor_b_27 & cin_27; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_27 = {cout_27,sum_27}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire [6:0] io_out_0_lo_lo = {temp_6[0],temp_5[0],temp_4[0],temp_3[0],temp_2[0],temp_1[0],temp_0[0]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [13:0] io_out_0_lo = {temp_13[0],temp_12[0],temp_11[0],temp_10[0],temp_9[0],temp_8[0],temp_7[0],io_out_0_lo_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [6:0] io_out_0_hi_lo = {temp_20[0],temp_19[0],temp_18[0],temp_17[0],temp_16[0],temp_15[0],temp_14[0]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [13:0] io_out_0_hi = {temp_27[0],temp_26[0],temp_25[0],temp_24[0],temp_23[0],temp_22[0],temp_21[0],io_out_0_hi_lo
    }; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [6:0] io_out_1_lo_lo = {temp_6[1],temp_5[1],temp_4[1],temp_3[1],temp_2[1],temp_1[1],temp_0[1]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [13:0] io_out_1_lo = {temp_13[1],temp_12[1],temp_11[1],temp_10[1],temp_9[1],temp_8[1],temp_7[1],io_out_1_lo_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [6:0] io_out_1_hi_lo = {temp_20[1],temp_19[1],temp_18[1],temp_17[1],temp_16[1],temp_15[1],temp_14[1]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [13:0] io_out_1_hi = {temp_27[1],temp_26[1],temp_25[1],temp_24[1],temp_23[1],temp_22[1],temp_21[1],io_out_1_hi_lo
    }; // @[src/main/scala/fudian/FDIV.scala 685:54]
  assign io_out_0 = {io_out_0_hi,io_out_0_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  assign io_out_1 = {io_out_1_hi,io_out_1_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
endmodule
module CSA3_2_6(
  input  [12:0] io_in_0, // @[src/main/scala/fudian/FDIV.scala 669:14]
  input  [12:0] io_in_1, // @[src/main/scala/fudian/FDIV.scala 669:14]
  input  [12:0] io_in_2, // @[src/main/scala/fudian/FDIV.scala 669:14]
  output [12:0] io_out_0, // @[src/main/scala/fudian/FDIV.scala 669:14]
  output [12:0] io_out_1 // @[src/main/scala/fudian/FDIV.scala 669:14]
);
  wire  a = io_in_0[0]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b = io_in_1[0]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin = io_in_2[0]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b = a ^ b; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b = a & b; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum = a_xor_b ^ cin; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout = a_and_b | a_xor_b & cin; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_0 = {cout,sum}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_1 = io_in_0[1]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_1 = io_in_1[1]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_1 = io_in_2[1]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_1 = a_1 ^ b_1; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_1 = a_1 & b_1; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_1 = a_xor_b_1 ^ cin_1; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_1 = a_and_b_1 | a_xor_b_1 & cin_1; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_1 = {cout_1,sum_1}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_2 = io_in_0[2]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_2 = io_in_1[2]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_2 = io_in_2[2]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_2 = a_2 ^ b_2; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_2 = a_2 & b_2; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_2 = a_xor_b_2 ^ cin_2; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_2 = a_and_b_2 | a_xor_b_2 & cin_2; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_2 = {cout_2,sum_2}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_3 = io_in_0[3]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_3 = io_in_1[3]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_3 = io_in_2[3]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_3 = a_3 ^ b_3; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_3 = a_3 & b_3; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_3 = a_xor_b_3 ^ cin_3; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_3 = a_and_b_3 | a_xor_b_3 & cin_3; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_3 = {cout_3,sum_3}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_4 = io_in_0[4]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_4 = io_in_1[4]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_4 = io_in_2[4]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_4 = a_4 ^ b_4; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_4 = a_4 & b_4; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_4 = a_xor_b_4 ^ cin_4; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_4 = a_and_b_4 | a_xor_b_4 & cin_4; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_4 = {cout_4,sum_4}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_5 = io_in_0[5]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_5 = io_in_1[5]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_5 = io_in_2[5]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_5 = a_5 ^ b_5; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_5 = a_5 & b_5; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_5 = a_xor_b_5 ^ cin_5; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_5 = a_and_b_5 | a_xor_b_5 & cin_5; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_5 = {cout_5,sum_5}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_6 = io_in_0[6]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_6 = io_in_1[6]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_6 = io_in_2[6]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_6 = a_6 ^ b_6; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_6 = a_6 & b_6; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_6 = a_xor_b_6 ^ cin_6; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_6 = a_and_b_6 | a_xor_b_6 & cin_6; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_6 = {cout_6,sum_6}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_7 = io_in_0[7]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_7 = io_in_1[7]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_7 = io_in_2[7]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_7 = a_7 ^ b_7; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_7 = a_7 & b_7; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_7 = a_xor_b_7 ^ cin_7; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_7 = a_and_b_7 | a_xor_b_7 & cin_7; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_7 = {cout_7,sum_7}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_8 = io_in_0[8]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_8 = io_in_1[8]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_8 = io_in_2[8]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_8 = a_8 ^ b_8; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_8 = a_8 & b_8; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_8 = a_xor_b_8 ^ cin_8; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_8 = a_and_b_8 | a_xor_b_8 & cin_8; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_8 = {cout_8,sum_8}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_9 = io_in_0[9]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_9 = io_in_1[9]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_9 = io_in_2[9]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_9 = a_9 ^ b_9; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_9 = a_9 & b_9; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_9 = a_xor_b_9 ^ cin_9; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_9 = a_and_b_9 | a_xor_b_9 & cin_9; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_9 = {cout_9,sum_9}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_10 = io_in_0[10]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_10 = io_in_1[10]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_10 = io_in_2[10]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_10 = a_10 ^ b_10; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_10 = a_10 & b_10; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_10 = a_xor_b_10 ^ cin_10; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_10 = a_and_b_10 | a_xor_b_10 & cin_10; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_10 = {cout_10,sum_10}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_11 = io_in_0[11]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_11 = io_in_1[11]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_11 = io_in_2[11]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_11 = a_11 ^ b_11; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_11 = a_11 & b_11; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_11 = a_xor_b_11 ^ cin_11; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_11 = a_and_b_11 | a_xor_b_11 & cin_11; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_11 = {cout_11,sum_11}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_12 = io_in_0[12]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_12 = io_in_1[12]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_12 = io_in_2[12]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_12 = a_12 ^ b_12; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_12 = a_12 & b_12; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_12 = a_xor_b_12 ^ cin_12; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_12 = a_and_b_12 | a_xor_b_12 & cin_12; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_12 = {cout_12,sum_12}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire [5:0] io_out_0_lo = {temp_5[0],temp_4[0],temp_3[0],temp_2[0],temp_1[0],temp_0[0]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [6:0] io_out_0_hi = {temp_12[0],temp_11[0],temp_10[0],temp_9[0],temp_8[0],temp_7[0],temp_6[0]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [5:0] io_out_1_lo = {temp_5[1],temp_4[1],temp_3[1],temp_2[1],temp_1[1],temp_0[1]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [6:0] io_out_1_hi = {temp_12[1],temp_11[1],temp_10[1],temp_9[1],temp_8[1],temp_7[1],temp_6[1]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  assign io_out_0 = {io_out_0_hi,io_out_0_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  assign io_out_1 = {io_out_1_hi,io_out_1_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
endmodule
module DivIterModule(
  input         clock,
  input  [23:0] io_a, // @[src/main/scala/fudian/FDIV.scala 360:14]
  input  [23:0] io_d, // @[src/main/scala/fudian/FDIV.scala 360:14]
  input  [1:0]  io_state, // @[src/main/scala/fudian/FDIV.scala 360:14]
  input         io_lastIterDoHalf, // @[src/main/scala/fudian/FDIV.scala 360:14]
  input         io_sigCmp, // @[src/main/scala/fudian/FDIV.scala 360:14]
  output [27:0] io_rem, // @[src/main/scala/fudian/FDIV.scala 360:14]
  output [25:0] io_quot, // @[src/main/scala/fudian/FDIV.scala 360:14]
  output [25:0] io_quotM1 // @[src/main/scala/fudian/FDIV.scala 360:14]
);
`ifdef RANDOMIZE_REG_INIT
  reg [31:0] _RAND_0;
  reg [31:0] _RAND_1;
  reg [31:0] _RAND_2;
  reg [31:0] _RAND_3;
  reg [31:0] _RAND_4;
  reg [31:0] _RAND_5;
  reg [31:0] _RAND_6;
  reg [31:0] _RAND_7;
  reg [31:0] _RAND_8;
  reg [31:0] _RAND_9;
  reg [31:0] _RAND_10;
  reg [31:0] _RAND_11;
  reg [31:0] _RAND_12;
  reg [31:0] _RAND_13;
  reg [31:0] _RAND_14;
  reg [31:0] _RAND_15;
  reg [31:0] _RAND_16;
  reg [31:0] _RAND_17;
  reg [31:0] _RAND_18;
  reg [31:0] _RAND_19;
  reg [31:0] _RAND_20;
  reg [31:0] _RAND_21;
  reg [31:0] _RAND_22;
  reg [31:0] _RAND_23;
  reg [31:0] _RAND_24;
  reg [31:0] _RAND_25;
  reg [31:0] _RAND_26;
  reg [31:0] _RAND_27;
  reg [31:0] _RAND_28;
  reg [31:0] _RAND_29;
  reg [31:0] _RAND_30;
  reg [31:0] _RAND_31;
  reg [31:0] _RAND_32;
  reg [31:0] _RAND_33;
  reg [31:0] _RAND_34;
  reg [31:0] _RAND_35;
  reg [31:0] _RAND_36;
  reg [31:0] _RAND_37;
  reg [31:0] _RAND_38;
  reg [31:0] _RAND_39;
  reg [31:0] _RAND_40;
  reg [31:0] _RAND_41;
  reg [31:0] _RAND_42;
  reg [31:0] _RAND_43;
  reg [31:0] _RAND_44;
  reg [31:0] _RAND_45;
  reg [31:0] _RAND_46;
  reg [31:0] _RAND_47;
  reg [31:0] _RAND_48;
`endif // RANDOMIZE_REG_INIT
  wire [9:0] signs_csa_sel_0_io_in_0; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_0_io_in_1; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_0_io_in_2; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_0_io_out_1; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_1_io_in_0; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_1_io_in_1; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_1_io_in_2; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_1_io_out_1; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_2_io_in_0; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_2_io_in_1; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_2_io_in_2; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_2_io_out_1; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_3_io_in_0; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_3_io_in_1; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_3_io_in_2; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [9:0] signs_csa_sel_3_io_out_1; // @[src/main/scala/fudian/FDIV.scala 454:21]
  wire [27:0] csa_sel_wide_1_io_in_0; // @[src/main/scala/fudian/FDIV.scala 462:24]
  wire [27:0] csa_sel_wide_1_io_in_1; // @[src/main/scala/fudian/FDIV.scala 462:24]
  wire [27:0] csa_sel_wide_1_io_in_2; // @[src/main/scala/fudian/FDIV.scala 462:24]
  wire [27:0] csa_sel_wide_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 462:24]
  wire [27:0] csa_sel_wide_1_io_out_1; // @[src/main/scala/fudian/FDIV.scala 462:24]
  wire [27:0] csa_sel_wide_2_io_in_0; // @[src/main/scala/fudian/FDIV.scala 463:24]
  wire [27:0] csa_sel_wide_2_io_in_1; // @[src/main/scala/fudian/FDIV.scala 463:24]
  wire [27:0] csa_sel_wide_2_io_in_2; // @[src/main/scala/fudian/FDIV.scala 463:24]
  wire [27:0] csa_sel_wide_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 463:24]
  wire [27:0] csa_sel_wide_2_io_out_1; // @[src/main/scala/fudian/FDIV.scala 463:24]
  wire [12:0] csa_spec_0_io_in_0; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_0_io_in_1; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_0_io_in_2; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_0_io_out_1; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] signs2_csa_spec_0_0_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_0_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_0_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_0_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_1_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_1_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_1_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_1_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_2_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_2_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_2_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_2_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_3_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_3_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_3_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_0_3_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] csa_spec_1_io_in_0; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_1_io_in_1; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_1_io_in_2; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_1_io_out_1; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] signs2_csa_spec_1_0_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_0_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_0_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_0_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_1_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_1_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_1_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_1_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_2_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_2_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_2_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_2_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_3_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_3_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_3_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_1_3_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] csa_spec_2_io_in_0; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_2_io_in_1; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_2_io_in_2; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_2_io_out_1; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] signs2_csa_spec_2_0_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_0_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_0_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_0_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_1_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_1_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_1_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_1_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_2_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_2_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_2_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_2_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_3_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_3_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_3_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_2_3_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] csa_spec_3_io_in_0; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_3_io_in_1; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_3_io_in_2; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_3_io_out_1; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] signs2_csa_spec_3_0_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_0_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_0_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_0_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_1_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_1_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_1_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_1_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_2_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_2_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_2_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_2_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_3_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_3_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_3_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_3_3_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] csa_spec_4_io_in_0; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_4_io_in_1; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_4_io_in_2; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_4_io_out_0; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] csa_spec_4_io_out_1; // @[src/main/scala/fudian/FDIV.scala 476:22]
  wire [12:0] signs2_csa_spec_4_0_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_0_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_0_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_0_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_1_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_1_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_1_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_1_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_2_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_2_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_2_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_2_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_3_io_in_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_3_io_in_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_3_io_in_2; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [12:0] signs2_csa_spec_4_3_io_out_1; // @[src/main/scala/fudian/FDIV.scala 481:24]
  wire [27:0] _wsInit_T = {2'h0,io_a,2'h0}; // @[src/main/scala/fudian/FDIV.scala 374:34]
  wire [27:0] _wsInit_T_1 = {3'h0,io_a,1'h0}; // @[src/main/scala/fudian/FDIV.scala 374:65]
  wire [27:0] wsInit = io_sigCmp ? _wsInit_T : _wsInit_T_1; // @[src/main/scala/fudian/FDIV.scala 374:19]
  wire [2:0] lookup = io_d[22:20]; // @[src/main/scala/fudian/FDIV.scala 377:17]
  wire  _smallerThanM1_T_3 = 3'h1 == lookup; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire [5:0] _smallerThanM1_T_4 = 3'h1 == lookup ? 6'h3c : 6'h3d; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire  _smallerThanM1_T_5 = 3'h2 == lookup; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire [5:0] _smallerThanM1_T_6 = 3'h2 == lookup ? 6'h3c : _smallerThanM1_T_4; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire  _smallerThanM1_T_7 = 3'h3 == lookup; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire [5:0] _smallerThanM1_T_8 = 3'h3 == lookup ? 6'h3c : _smallerThanM1_T_6; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire  _smallerThanM1_T_9 = 3'h4 == lookup; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire [5:0] _smallerThanM1_T_10 = 3'h4 == lookup ? 6'h3b : _smallerThanM1_T_8; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire  _smallerThanM1_T_11 = 3'h5 == lookup; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire [5:0] _smallerThanM1_T_12 = 3'h5 == lookup ? 6'h3a : _smallerThanM1_T_10; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire  _smallerThanM1_T_13 = 3'h6 == lookup; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire [5:0] _smallerThanM1_T_14 = 3'h6 == lookup ? 6'h3a : _smallerThanM1_T_12; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire  _smallerThanM1_T_15 = 3'h7 == lookup; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire [5:0] _smallerThanM1_T_16 = 3'h7 == lookup ? 6'h3a : _smallerThanM1_T_14; // @[src/main/scala/fudian/FDIV.scala 379:74]
  wire [5:0] _GEN_50 = {{1'd0}, wsInit[25:21]}; // @[src/main/scala/fudian/FDIV.scala 379:45]
  wire [5:0] _smallerThanM1_T_18 = _GEN_50 + _smallerThanM1_T_16; // @[src/main/scala/fudian/FDIV.scala 379:45]
  wire  smallerThanM1 = _smallerThanM1_T_18[5]; // @[src/main/scala/fudian/FDIV.scala 379:105]
  wire [5:0] _smallerThanM2_T_4 = _smallerThanM1_T_3 ? 6'h32 : 6'h34; // @[src/main/scala/fudian/FDIV.scala 380:74]
  wire [5:0] _smallerThanM2_T_6 = _smallerThanM1_T_5 ? 6'h31 : _smallerThanM2_T_4; // @[src/main/scala/fudian/FDIV.scala 380:74]
  wire [5:0] _smallerThanM2_T_8 = _smallerThanM1_T_7 ? 6'h2f : _smallerThanM2_T_6; // @[src/main/scala/fudian/FDIV.scala 380:74]
  wire [5:0] _smallerThanM2_T_10 = _smallerThanM1_T_9 ? 6'h2e : _smallerThanM2_T_8; // @[src/main/scala/fudian/FDIV.scala 380:74]
  wire [5:0] _smallerThanM2_T_12 = _smallerThanM1_T_11 ? 6'h2c : _smallerThanM2_T_10; // @[src/main/scala/fudian/FDIV.scala 380:74]
  wire [5:0] _smallerThanM2_T_14 = _smallerThanM1_T_13 ? 6'h2b : _smallerThanM2_T_12; // @[src/main/scala/fudian/FDIV.scala 380:74]
  wire [5:0] _smallerThanM2_T_16 = _smallerThanM1_T_15 ? 6'h29 : _smallerThanM2_T_14; // @[src/main/scala/fudian/FDIV.scala 380:74]
  wire [5:0] _smallerThanM2_T_18 = _GEN_50 + _smallerThanM2_T_16; // @[src/main/scala/fudian/FDIV.scala 380:45]
  wire  smallerThanM2 = _smallerThanM2_T_18[5]; // @[src/main/scala/fudian/FDIV.scala 380:105]
  wire [24:0] dPos = {1'h0,io_d}; // @[src/main/scala/fudian/FDIV.scala 386:17]
  wire [24:0] dNeg = 25'h0 - dPos; // @[src/main/scala/fudian/FDIV.scala 387:14]
  wire [9:0] _signs_T_16 = {signs_csa_sel_3_io_out_1[8:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 459:43]
  wire [9:0] _signs_T_18 = signs_csa_sel_3_io_out_0 + _signs_T_16; // @[src/main/scala/fudian/FDIV.scala 459:20]
  wire  signs_3 = _signs_T_18[9]; // @[src/main/scala/fudian/FDIV.scala 459:49]
  wire [9:0] _signs_T_11 = {signs_csa_sel_2_io_out_1[8:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 459:43]
  wire [9:0] _signs_T_13 = signs_csa_sel_2_io_out_0 + _signs_T_11; // @[src/main/scala/fudian/FDIV.scala 459:20]
  wire  signs_2 = _signs_T_13[9]; // @[src/main/scala/fudian/FDIV.scala 459:49]
  wire [9:0] _signs_T_6 = {signs_csa_sel_1_io_out_1[8:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 459:43]
  wire [9:0] _signs_T_8 = signs_csa_sel_1_io_out_0 + _signs_T_6; // @[src/main/scala/fudian/FDIV.scala 459:20]
  wire  signs_1 = _signs_T_8[9]; // @[src/main/scala/fudian/FDIV.scala 459:49]
  wire [9:0] _signs_T_1 = {signs_csa_sel_0_io_out_1[8:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 459:43]
  wire [9:0] _signs_T_3 = signs_csa_sel_0_io_out_0 + _signs_T_1; // @[src/main/scala/fudian/FDIV.scala 459:20]
  wire  signs_0 = _signs_T_3[9]; // @[src/main/scala/fudian/FDIV.scala 459:49]
  wire [3:0] _qNext_T = {signs_3,signs_2,signs_1,signs_0}; // @[src/main/scala/fudian/FDIV.scala 461:29]
  wire  _qNext_sel_q_4_T_3 = ~_qNext_T[2]; // @[src/main/scala/fudian/FDIV.scala 643:32]
  wire  _qNext_sel_q_4_T_6 = ~_qNext_T[1]; // @[src/main/scala/fudian/FDIV.scala 643:47]
  wire  qNext_sel_q_4 = ~_qNext_T[3] & ~_qNext_T[2] & ~_qNext_T[1]; // @[src/main/scala/fudian/FDIV.scala 643:44]
  wire  qNext_sel_q_3 = _qNext_T[3] & _qNext_sel_q_4_T_3 & _qNext_sel_q_4_T_6; // @[src/main/scala/fudian/FDIV.scala 642:42]
  wire  qNext_sel_q_2 = _qNext_T[2] & _qNext_sel_q_4_T_6; // @[src/main/scala/fudian/FDIV.scala 641:27]
  wire  qNext_sel_q_1 = ~_qNext_T[0] & _qNext_T[1] & _qNext_T[2]; // @[src/main/scala/fudian/FDIV.scala 640:42]
  wire  qNext_sel_q_0 = _qNext_T[0] & _qNext_T[1] & _qNext_T[2]; // @[src/main/scala/fudian/FDIV.scala 639:40]
  wire [4:0] qNext = {qNext_sel_q_4,qNext_sel_q_3,qNext_sel_q_2,qNext_sel_q_1,qNext_sel_q_0}; // @[src/main/scala/fudian/FDIV.scala 644:10]
  wire [12:0] _signs2_T_16 = {signs2_csa_spec_0_3_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_18 = signs2_csa_spec_0_3_io_out_0 + _signs2_T_16; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2__3 = _signs2_T_18[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_11 = {signs2_csa_spec_0_2_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_13 = signs2_csa_spec_0_2_io_out_0 + _signs2_T_11; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2__2 = _signs2_T_13[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_6 = {signs2_csa_spec_0_1_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_8 = signs2_csa_spec_0_1_io_out_0 + _signs2_T_6; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2__1 = _signs2_T_8[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_1 = {signs2_csa_spec_0_0_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_3 = signs2_csa_spec_0_0_io_out_0 + _signs2_T_1; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2__0 = _signs2_T_3[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [3:0] _qVec2_T = {signs2__3,signs2__2,signs2__1,signs2__0}; // @[src/main/scala/fudian/FDIV.scala 487:35]
  wire  _qVec2_spec_q_0_4_T_3 = ~_qVec2_T[2]; // @[src/main/scala/fudian/FDIV.scala 643:32]
  wire  _qVec2_spec_q_0_4_T_6 = ~_qVec2_T[1]; // @[src/main/scala/fudian/FDIV.scala 643:47]
  wire  qVec2_spec_q_0_4 = ~_qVec2_T[3] & ~_qVec2_T[2] & ~_qVec2_T[1]; // @[src/main/scala/fudian/FDIV.scala 643:44]
  wire  qVec2_spec_q_0_3 = _qVec2_T[3] & _qVec2_spec_q_0_4_T_3 & _qVec2_spec_q_0_4_T_6; // @[src/main/scala/fudian/FDIV.scala 642:42]
  wire  qVec2_spec_q_0_2 = _qVec2_T[2] & _qVec2_spec_q_0_4_T_6; // @[src/main/scala/fudian/FDIV.scala 641:27]
  wire  qVec2_spec_q_0_1 = ~_qVec2_T[0] & _qVec2_T[1] & _qVec2_T[2]; // @[src/main/scala/fudian/FDIV.scala 640:42]
  wire  qVec2_spec_q_0_0 = _qVec2_T[0] & _qVec2_T[1] & _qVec2_T[2]; // @[src/main/scala/fudian/FDIV.scala 639:40]
  wire [4:0] qVec2 = {qVec2_spec_q_0_4,qVec2_spec_q_0_3,qVec2_spec_q_0_2,qVec2_spec_q_0_1,qVec2_spec_q_0_0}; // @[src/main/scala/fudian/FDIV.scala 644:10]
  wire [4:0] _qNext2_T_5 = qNext[0] ? qVec2 : 5'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_T_36 = {signs2_csa_spec_1_3_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_38 = signs2_csa_spec_1_3_io_out_0 + _signs2_T_36; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_1_3 = _signs2_T_38[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_31 = {signs2_csa_spec_1_2_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_33 = signs2_csa_spec_1_2_io_out_0 + _signs2_T_31; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_1_2 = _signs2_T_33[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_26 = {signs2_csa_spec_1_1_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_28 = signs2_csa_spec_1_1_io_out_0 + _signs2_T_26; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_1_1 = _signs2_T_28[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_21 = {signs2_csa_spec_1_0_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_23 = signs2_csa_spec_1_0_io_out_0 + _signs2_T_21; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_1_0 = _signs2_T_23[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [3:0] _qVec2_T_1 = {signs2_1_3,signs2_1_2,signs2_1_1,signs2_1_0}; // @[src/main/scala/fudian/FDIV.scala 487:35]
  wire  _qVec2_spec_q_1_4_T_3 = ~_qVec2_T_1[2]; // @[src/main/scala/fudian/FDIV.scala 643:32]
  wire  _qVec2_spec_q_1_4_T_6 = ~_qVec2_T_1[1]; // @[src/main/scala/fudian/FDIV.scala 643:47]
  wire  qVec2_spec_q_1_4 = ~_qVec2_T_1[3] & ~_qVec2_T_1[2] & ~_qVec2_T_1[1]; // @[src/main/scala/fudian/FDIV.scala 643:44]
  wire  qVec2_spec_q_1_3 = _qVec2_T_1[3] & _qVec2_spec_q_1_4_T_3 & _qVec2_spec_q_1_4_T_6; // @[src/main/scala/fudian/FDIV.scala 642:42]
  wire  qVec2_spec_q_1_2 = _qVec2_T_1[2] & _qVec2_spec_q_1_4_T_6; // @[src/main/scala/fudian/FDIV.scala 641:27]
  wire  qVec2_spec_q_1_1 = ~_qVec2_T_1[0] & _qVec2_T_1[1] & _qVec2_T_1[2]; // @[src/main/scala/fudian/FDIV.scala 640:42]
  wire  qVec2_spec_q_1_0 = _qVec2_T_1[0] & _qVec2_T_1[1] & _qVec2_T_1[2]; // @[src/main/scala/fudian/FDIV.scala 639:40]
  wire [4:0] qVec2_1 = {qVec2_spec_q_1_4,qVec2_spec_q_1_3,qVec2_spec_q_1_2,qVec2_spec_q_1_1,qVec2_spec_q_1_0}; // @[src/main/scala/fudian/FDIV.scala 644:10]
  wire [4:0] _qNext2_T_6 = qNext[1] ? qVec2_1 : 5'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [4:0] _qNext2_T_10 = _qNext2_T_5 | _qNext2_T_6; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_T_56 = {signs2_csa_spec_2_3_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_58 = signs2_csa_spec_2_3_io_out_0 + _signs2_T_56; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_2_3 = _signs2_T_58[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_51 = {signs2_csa_spec_2_2_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_53 = signs2_csa_spec_2_2_io_out_0 + _signs2_T_51; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_2_2 = _signs2_T_53[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_46 = {signs2_csa_spec_2_1_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_48 = signs2_csa_spec_2_1_io_out_0 + _signs2_T_46; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_2_1 = _signs2_T_48[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_41 = {signs2_csa_spec_2_0_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_43 = signs2_csa_spec_2_0_io_out_0 + _signs2_T_41; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_2_0 = _signs2_T_43[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [3:0] _qVec2_T_2 = {signs2_2_3,signs2_2_2,signs2_2_1,signs2_2_0}; // @[src/main/scala/fudian/FDIV.scala 487:35]
  wire  _qVec2_spec_q_2_4_T_3 = ~_qVec2_T_2[2]; // @[src/main/scala/fudian/FDIV.scala 643:32]
  wire  _qVec2_spec_q_2_4_T_6 = ~_qVec2_T_2[1]; // @[src/main/scala/fudian/FDIV.scala 643:47]
  wire  qVec2_spec_q_2_4 = ~_qVec2_T_2[3] & ~_qVec2_T_2[2] & ~_qVec2_T_2[1]; // @[src/main/scala/fudian/FDIV.scala 643:44]
  wire  qVec2_spec_q_2_3 = _qVec2_T_2[3] & _qVec2_spec_q_2_4_T_3 & _qVec2_spec_q_2_4_T_6; // @[src/main/scala/fudian/FDIV.scala 642:42]
  wire  qVec2_spec_q_2_2 = _qVec2_T_2[2] & _qVec2_spec_q_2_4_T_6; // @[src/main/scala/fudian/FDIV.scala 641:27]
  wire  qVec2_spec_q_2_1 = ~_qVec2_T_2[0] & _qVec2_T_2[1] & _qVec2_T_2[2]; // @[src/main/scala/fudian/FDIV.scala 640:42]
  wire  qVec2_spec_q_2_0 = _qVec2_T_2[0] & _qVec2_T_2[1] & _qVec2_T_2[2]; // @[src/main/scala/fudian/FDIV.scala 639:40]
  wire [4:0] qVec2_2 = {qVec2_spec_q_2_4,qVec2_spec_q_2_3,qVec2_spec_q_2_2,qVec2_spec_q_2_1,qVec2_spec_q_2_0}; // @[src/main/scala/fudian/FDIV.scala 644:10]
  wire [4:0] _qNext2_T_7 = qNext[2] ? qVec2_2 : 5'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [4:0] _qNext2_T_11 = _qNext2_T_10 | _qNext2_T_7; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_T_76 = {signs2_csa_spec_3_3_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_78 = signs2_csa_spec_3_3_io_out_0 + _signs2_T_76; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_3_3 = _signs2_T_78[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_71 = {signs2_csa_spec_3_2_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_73 = signs2_csa_spec_3_2_io_out_0 + _signs2_T_71; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_3_2 = _signs2_T_73[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_66 = {signs2_csa_spec_3_1_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_68 = signs2_csa_spec_3_1_io_out_0 + _signs2_T_66; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_3_1 = _signs2_T_68[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_61 = {signs2_csa_spec_3_0_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_63 = signs2_csa_spec_3_0_io_out_0 + _signs2_T_61; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_3_0 = _signs2_T_63[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [3:0] _qVec2_T_3 = {signs2_3_3,signs2_3_2,signs2_3_1,signs2_3_0}; // @[src/main/scala/fudian/FDIV.scala 487:35]
  wire  _qVec2_spec_q_3_4_T_3 = ~_qVec2_T_3[2]; // @[src/main/scala/fudian/FDIV.scala 643:32]
  wire  _qVec2_spec_q_3_4_T_6 = ~_qVec2_T_3[1]; // @[src/main/scala/fudian/FDIV.scala 643:47]
  wire  qVec2_spec_q_3_4 = ~_qVec2_T_3[3] & ~_qVec2_T_3[2] & ~_qVec2_T_3[1]; // @[src/main/scala/fudian/FDIV.scala 643:44]
  wire  qVec2_spec_q_3_3 = _qVec2_T_3[3] & _qVec2_spec_q_3_4_T_3 & _qVec2_spec_q_3_4_T_6; // @[src/main/scala/fudian/FDIV.scala 642:42]
  wire  qVec2_spec_q_3_2 = _qVec2_T_3[2] & _qVec2_spec_q_3_4_T_6; // @[src/main/scala/fudian/FDIV.scala 641:27]
  wire  qVec2_spec_q_3_1 = ~_qVec2_T_3[0] & _qVec2_T_3[1] & _qVec2_T_3[2]; // @[src/main/scala/fudian/FDIV.scala 640:42]
  wire  qVec2_spec_q_3_0 = _qVec2_T_3[0] & _qVec2_T_3[1] & _qVec2_T_3[2]; // @[src/main/scala/fudian/FDIV.scala 639:40]
  wire [4:0] qVec2_3 = {qVec2_spec_q_3_4,qVec2_spec_q_3_3,qVec2_spec_q_3_2,qVec2_spec_q_3_1,qVec2_spec_q_3_0}; // @[src/main/scala/fudian/FDIV.scala 644:10]
  wire [4:0] _qNext2_T_8 = qNext[3] ? qVec2_3 : 5'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [4:0] _qNext2_T_12 = _qNext2_T_11 | _qNext2_T_8; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_T_96 = {signs2_csa_spec_4_3_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_98 = signs2_csa_spec_4_3_io_out_0 + _signs2_T_96; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_4_3 = _signs2_T_98[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_91 = {signs2_csa_spec_4_2_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_93 = signs2_csa_spec_4_2_io_out_0 + _signs2_T_91; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_4_2 = _signs2_T_93[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_86 = {signs2_csa_spec_4_1_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_88 = signs2_csa_spec_4_1_io_out_0 + _signs2_T_86; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_4_1 = _signs2_T_88[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [12:0] _signs2_T_81 = {signs2_csa_spec_4_0_io_out_1[11:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 485:48]
  wire [12:0] _signs2_T_83 = signs2_csa_spec_4_0_io_out_0 + _signs2_T_81; // @[src/main/scala/fudian/FDIV.scala 485:23]
  wire  signs2_4_0 = _signs2_T_83[12]; // @[src/main/scala/fudian/FDIV.scala 485:54]
  wire [3:0] _qVec2_T_4 = {signs2_4_3,signs2_4_2,signs2_4_1,signs2_4_0}; // @[src/main/scala/fudian/FDIV.scala 487:35]
  wire  _qVec2_spec_q_4_4_T_3 = ~_qVec2_T_4[2]; // @[src/main/scala/fudian/FDIV.scala 643:32]
  wire  _qVec2_spec_q_4_4_T_6 = ~_qVec2_T_4[1]; // @[src/main/scala/fudian/FDIV.scala 643:47]
  wire  qVec2_spec_q_4_4 = ~_qVec2_T_4[3] & ~_qVec2_T_4[2] & ~_qVec2_T_4[1]; // @[src/main/scala/fudian/FDIV.scala 643:44]
  wire  qVec2_spec_q_4_3 = _qVec2_T_4[3] & _qVec2_spec_q_4_4_T_3 & _qVec2_spec_q_4_4_T_6; // @[src/main/scala/fudian/FDIV.scala 642:42]
  wire  qVec2_spec_q_4_2 = _qVec2_T_4[2] & _qVec2_spec_q_4_4_T_6; // @[src/main/scala/fudian/FDIV.scala 641:27]
  wire  qVec2_spec_q_4_1 = ~_qVec2_T_4[0] & _qVec2_T_4[1] & _qVec2_T_4[2]; // @[src/main/scala/fudian/FDIV.scala 640:42]
  wire  qVec2_spec_q_4_0 = _qVec2_T_4[0] & _qVec2_T_4[1] & _qVec2_T_4[2]; // @[src/main/scala/fudian/FDIV.scala 639:40]
  wire [4:0] qVec2_4 = {qVec2_spec_q_4_4,qVec2_spec_q_4_3,qVec2_spec_q_4_2,qVec2_spec_q_4_1,qVec2_spec_q_4_0}; // @[src/main/scala/fudian/FDIV.scala 644:10]
  wire [4:0] _qNext2_T_9 = qNext[4] ? qVec2_4 : 5'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [4:0] qNext2 = _qNext2_T_12 | _qNext2_T_9; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire  _qPrevReg_T_4 = io_state[0] | io_state[1]; // @[src/main/scala/fudian/FDIV.scala 417:79]
  reg [7:0] qPrevReg; // @[src/main/scala/fudian/FDIV.scala 417:27]
  reg [27:0] wsReg; // @[src/main/scala/fudian/FDIV.scala 418:24]
  wire [28:0] _wcIter_T = {csa_sel_wide_1_io_out_1, 1'h0}; // @[src/main/scala/fudian/FDIV.scala 471:56]
  wire [28:0] _wcIter_T_2 = {csa_sel_wide_2_io_out_1, 1'h0}; // @[src/main/scala/fudian/FDIV.scala 471:97]
  reg [27:0] wcReg; // @[src/main/scala/fudian/FDIV.scala 419:24]
  reg [25:0] quotIterReg; // @[src/main/scala/fudian/FDIV.scala 420:30]
  wire [27:0] _quotHalfIter_quotNext_T_1 = {quotIterReg, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 651:21]
  wire [27:0] _quotHalfIter_quotNext_T_2 = _quotHalfIter_quotNext_T_1 | 28'h2; // @[src/main/scala/fudian/FDIV.scala 651:26]
  wire [27:0] _quotHalfIter_quotNext_T_15 = qPrevReg[4] ? _quotHalfIter_quotNext_T_2 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotHalfIter_quotNext_T_5 = _quotHalfIter_quotNext_T_1 | 28'h1; // @[src/main/scala/fudian/FDIV.scala 652:26]
  wire [27:0] _quotHalfIter_quotNext_T_16 = qPrevReg[3] ? _quotHalfIter_quotNext_T_5 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotHalfIter_quotNext_T_20 = _quotHalfIter_quotNext_T_15 | _quotHalfIter_quotNext_T_16; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotHalfIter_quotNext_T_17 = qPrevReg[2] ? _quotHalfIter_quotNext_T_1 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotHalfIter_quotNext_T_21 = _quotHalfIter_quotNext_T_20 | _quotHalfIter_quotNext_T_17; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  reg [25:0] quotM1IterReg; // @[src/main/scala/fudian/FDIV.scala 421:32]
  wire [27:0] _quotHalfIter_quotNext_T_10 = {quotM1IterReg, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 654:23]
  wire [27:0] _quotHalfIter_quotNext_T_11 = _quotHalfIter_quotNext_T_10 | 28'h3; // @[src/main/scala/fudian/FDIV.scala 654:28]
  wire [27:0] _quotHalfIter_quotNext_T_18 = qPrevReg[1] ? _quotHalfIter_quotNext_T_11 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotHalfIter_quotNext_T_22 = _quotHalfIter_quotNext_T_21 | _quotHalfIter_quotNext_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotHalfIter_quotNext_T_14 = _quotHalfIter_quotNext_T_10 | 28'h2; // @[src/main/scala/fudian/FDIV.scala 655:28]
  wire [27:0] _quotHalfIter_quotNext_T_19 = qPrevReg[0] ? _quotHalfIter_quotNext_T_14 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] quotHalfIter_quotNext = _quotHalfIter_quotNext_T_22 | _quotHalfIter_quotNext_T_19; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [25:0] quotHalfIter = quotHalfIter_quotNext[25:0]; // @[src/main/scala/fudian/FDIV.scala 664:14]
  wire [27:0] _quotIterNext_quotNext_T_1 = {quotHalfIter, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 651:21]
  wire [27:0] _quotIterNext_quotNext_T_2 = _quotIterNext_quotNext_T_1 | 28'h2; // @[src/main/scala/fudian/FDIV.scala 651:26]
  wire [27:0] _quotIterNext_quotNext_T_15 = qNext[4] ? _quotIterNext_quotNext_T_2 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotIterNext_quotNext_T_5 = _quotIterNext_quotNext_T_1 | 28'h1; // @[src/main/scala/fudian/FDIV.scala 652:26]
  wire [27:0] _quotIterNext_quotNext_T_16 = qNext[3] ? _quotIterNext_quotNext_T_5 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotIterNext_quotNext_T_20 = _quotIterNext_quotNext_T_15 | _quotIterNext_quotNext_T_16; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotIterNext_quotNext_T_17 = qNext[2] ? _quotIterNext_quotNext_T_1 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotIterNext_quotNext_T_21 = _quotIterNext_quotNext_T_20 | _quotIterNext_quotNext_T_17; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1HalfIter_quotM1Next_T_15 = qPrevReg[4] ? _quotHalfIter_quotNext_T_5 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1HalfIter_quotM1Next_T_16 = qPrevReg[3] ? _quotHalfIter_quotNext_T_1 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1HalfIter_quotM1Next_T_20 = _quotM1HalfIter_quotM1Next_T_15 | _quotM1HalfIter_quotM1Next_T_16; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1HalfIter_quotM1Next_T_17 = qPrevReg[2] ? _quotHalfIter_quotNext_T_11 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1HalfIter_quotM1Next_T_21 = _quotM1HalfIter_quotM1Next_T_20 | _quotM1HalfIter_quotM1Next_T_17; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1HalfIter_quotM1Next_T_18 = qPrevReg[1] ? _quotHalfIter_quotNext_T_14 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1HalfIter_quotM1Next_T_22 = _quotM1HalfIter_quotM1Next_T_21 | _quotM1HalfIter_quotM1Next_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1HalfIter_quotM1Next_T_14 = _quotHalfIter_quotNext_T_10 | 28'h1; // @[src/main/scala/fudian/FDIV.scala 662:28]
  wire [27:0] _quotM1HalfIter_quotM1Next_T_19 = qPrevReg[0] ? _quotM1HalfIter_quotM1Next_T_14 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] quotM1HalfIter_quotM1Next = _quotM1HalfIter_quotM1Next_T_22 | _quotM1HalfIter_quotM1Next_T_19; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [25:0] quotM1HalfIter = quotM1HalfIter_quotM1Next[25:0]; // @[src/main/scala/fudian/FDIV.scala 664:38]
  wire [27:0] _quotIterNext_quotNext_T_10 = {quotM1HalfIter, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 654:23]
  wire [27:0] _quotIterNext_quotNext_T_11 = _quotIterNext_quotNext_T_10 | 28'h3; // @[src/main/scala/fudian/FDIV.scala 654:28]
  wire [27:0] _quotIterNext_quotNext_T_18 = qNext[1] ? _quotIterNext_quotNext_T_11 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotIterNext_quotNext_T_22 = _quotIterNext_quotNext_T_21 | _quotIterNext_quotNext_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotIterNext_quotNext_T_14 = _quotIterNext_quotNext_T_10 | 28'h2; // @[src/main/scala/fudian/FDIV.scala 655:28]
  wire [27:0] _quotIterNext_quotNext_T_19 = qNext[0] ? _quotIterNext_quotNext_T_14 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] quotIterNext_quotNext = _quotIterNext_quotNext_T_22 | _quotIterNext_quotNext_T_19; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1IterNext_quotM1Next_T_15 = qNext[4] ? _quotIterNext_quotNext_T_5 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1IterNext_quotM1Next_T_16 = qNext[3] ? _quotIterNext_quotNext_T_1 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1IterNext_quotM1Next_T_20 = _quotM1IterNext_quotM1Next_T_15 | _quotM1IterNext_quotM1Next_T_16; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1IterNext_quotM1Next_T_17 = qNext[2] ? _quotIterNext_quotNext_T_11 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1IterNext_quotM1Next_T_21 = _quotM1IterNext_quotM1Next_T_20 | _quotM1IterNext_quotM1Next_T_17; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1IterNext_quotM1Next_T_18 = qNext[1] ? _quotIterNext_quotNext_T_14 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1IterNext_quotM1Next_T_22 = _quotM1IterNext_quotM1Next_T_21 | _quotM1IterNext_quotM1Next_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _quotM1IterNext_quotM1Next_T_14 = _quotIterNext_quotNext_T_10 | 28'h1; // @[src/main/scala/fudian/FDIV.scala 662:28]
  wire [27:0] _quotM1IterNext_quotM1Next_T_19 = qNext[0] ? _quotM1IterNext_quotM1Next_T_14 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] quotM1IterNext_quotM1Next = _quotM1IterNext_quotM1Next_T_22 | _quotM1IterNext_quotM1Next_T_19; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [5:0] _T_2 = _smallerThanM1_T_3 ? 6'hf : 6'hd; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_4 = _smallerThanM1_T_5 ? 6'h10 : _T_2; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_6 = _smallerThanM1_T_7 ? 6'h12 : _T_4; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_8 = _smallerThanM1_T_9 ? 6'h13 : _T_6; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_10 = _smallerThanM1_T_11 ? 6'h15 : _T_8; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_12 = _smallerThanM1_T_13 ? 6'h16 : _T_10; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_14 = _smallerThanM1_T_15 ? 6'h18 : _T_12; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire  signBit = _T_14[5]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [3:0] _T_16 = signBit ? 4'hf : 4'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [11:0] mNeg_0 = {_T_16,_T_14,2'h0}; // @[src/main/scala/fudian/FDIV.scala 425:8]
  wire [5:0] _T_21 = _smallerThanM1_T_3 ? 6'h6 : 6'h4; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_23 = _smallerThanM1_T_5 ? 6'h6 : _T_21; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_25 = _smallerThanM1_T_7 ? 6'h6 : _T_23; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_27 = _smallerThanM1_T_9 ? 6'h8 : _T_25; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_29 = _smallerThanM1_T_11 ? 6'h8 : _T_27; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_31 = _smallerThanM1_T_13 ? 6'h8 : _T_29; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire [5:0] _T_33 = _smallerThanM1_T_15 ? 6'h8 : _T_31; // @[src/main/scala/fudian/FDIV.scala 425:44]
  wire  signBit_1 = _T_33[5]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [3:0] _T_35 = signBit_1 ? 4'hf : 4'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [11:0] mNeg_1 = {_T_35,_T_33,2'h0}; // @[src/main/scala/fudian/FDIV.scala 425:8]
  wire  signBit_2 = _smallerThanM1_T_16[5]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [3:0] _T_54 = signBit_2 ? 4'hf : 4'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [11:0] mNeg_2 = {_T_54,_smallerThanM1_T_16,2'h0}; // @[src/main/scala/fudian/FDIV.scala 425:8]
  wire  signBit_3 = _smallerThanM2_T_16[5]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [3:0] _T_73 = signBit_3 ? 4'hf : 4'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [11:0] mNeg_3 = {_T_73,_smallerThanM2_T_16,2'h0}; // @[src/main/scala/fudian/FDIV.scala 425:8]
  wire  signBit_4 = dPos[24]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [27:0] udNeg_0 = {signBit_4,1'h0,io_d,2'h0}; // @[src/main/scala/fudian/FDIV.scala 429:8]
  wire [1:0] _T_79 = signBit_4 ? 2'h3 : 2'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [27:0] udNeg_1 = {_T_79,1'h0,io_d,1'h0}; // @[src/main/scala/fudian/FDIV.scala 430:8]
  wire  signBit_6 = dNeg[24]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [1:0] _T_83 = signBit_6 ? 2'h3 : 2'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [27:0] udNeg_3 = {_T_83,dNeg,1'h0}; // @[src/main/scala/fudian/FDIV.scala 432:8]
  wire [27:0] udNeg_4 = {signBit_6,dNeg,2'h0}; // @[src/main/scala/fudian/FDIV.scala 433:8]
  wire [9:0] rudNeg_0 = udNeg_0[26:17]; // @[src/main/scala/fudian/FDIV.scala 436:50]
  wire [9:0] rudNeg_1 = udNeg_1[26:17]; // @[src/main/scala/fudian/FDIV.scala 436:50]
  wire [9:0] rudNeg_3 = udNeg_3[26:17]; // @[src/main/scala/fudian/FDIV.scala 436:50]
  wire [9:0] rudNeg_4 = udNeg_4[26:17]; // @[src/main/scala/fudian/FDIV.scala 436:50]
  wire [11:0] r2udNeg_0 = udNeg_0[26:15]; // @[src/main/scala/fudian/FDIV.scala 437:51]
  wire [11:0] r2udNeg_1 = udNeg_1[26:15]; // @[src/main/scala/fudian/FDIV.scala 437:51]
  wire [11:0] r2udNeg_3 = udNeg_3[26:15]; // @[src/main/scala/fudian/FDIV.scala 437:51]
  wire [11:0] r2udNeg_4 = udNeg_4[26:15]; // @[src/main/scala/fudian/FDIV.scala 437:51]
  wire  signBit_8 = rudNeg_0[9]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [9:0] _T_99 = {signBit_8,rudNeg_0[9:1]}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [9:0] rudPmNeg_0_0 = _T_99 + mNeg_0[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_0_1 = _T_99 + mNeg_1[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_0_2 = _T_99 + mNeg_2[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_0_3 = _T_99 + mNeg_3[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire  signBit_12 = rudNeg_1[9]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [9:0] _T_119 = {signBit_12,rudNeg_1[9:1]}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [9:0] rudPmNeg_1_0 = _T_119 + mNeg_0[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_1_1 = _T_119 + mNeg_1[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_1_2 = _T_119 + mNeg_2[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_1_3 = _T_119 + mNeg_3[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [10:0] _T_141 = {{1'd0}, mNeg_0[10:1]}; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_2_0 = _T_141[9:0]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [10:0] _T_146 = {{1'd0}, mNeg_1[10:1]}; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_2_1 = _T_146[9:0]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [10:0] _T_151 = {{1'd0}, mNeg_2[10:1]}; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_2_2 = _T_151[9:0]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [10:0] _T_156 = {{1'd0}, mNeg_3[10:1]}; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_2_3 = _T_156[9:0]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire  signBit_20 = rudNeg_3[9]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [9:0] _T_159 = {signBit_20,rudNeg_3[9:1]}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [9:0] rudPmNeg_3_0 = _T_159 + mNeg_0[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_3_1 = _T_159 + mNeg_1[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_3_2 = _T_159 + mNeg_2[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_3_3 = _T_159 + mNeg_3[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire  signBit_24 = rudNeg_4[9]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [9:0] _T_179 = {signBit_24,rudNeg_4[9:1]}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [9:0] rudPmNeg_4_0 = _T_179 + mNeg_0[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_4_1 = _T_179 + mNeg_1[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_4_2 = _T_179 + mNeg_2[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire [9:0] rudPmNeg_4_3 = _T_179 + mNeg_3[10:1]; // @[src/main/scala/fudian/FDIV.scala 439:103]
  wire  signBit_28 = r2udNeg_0[11]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [12:0] _T_198 = {signBit_28,r2udNeg_0}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire  signBit_29 = mNeg_0[11]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [12:0] _T_199 = {signBit_29,_T_16,_T_14,2'h0}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [12:0] r2udPmNeg_0_0 = _T_198 + _T_199; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire  signBit_31 = mNeg_1[11]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [12:0] _T_203 = {signBit_31,_T_35,_T_33,2'h0}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [12:0] r2udPmNeg_0_1 = _T_198 + _T_203; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire  signBit_33 = mNeg_2[11]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [12:0] _T_207 = {signBit_33,_T_54,_smallerThanM1_T_16,2'h0}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [12:0] r2udPmNeg_0_2 = _T_198 + _T_207; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire  signBit_35 = mNeg_3[11]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [12:0] _T_211 = {signBit_35,_T_73,_smallerThanM2_T_16,2'h0}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [12:0] r2udPmNeg_0_3 = _T_198 + _T_211; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire  signBit_36 = r2udNeg_1[11]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [12:0] _T_214 = {signBit_36,r2udNeg_1}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [12:0] r2udPmNeg_1_0 = _T_214 + _T_199; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_1_1 = _T_214 + _T_203; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_1_2 = _T_214 + _T_207; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_1_3 = _T_214 + _T_211; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [13:0] _T_232 = {{1'd0}, _T_199}; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_2_0 = _T_232[12:0]; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [13:0] _T_236 = {{1'd0}, _T_203}; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_2_1 = _T_236[12:0]; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [13:0] _T_240 = {{1'd0}, _T_207}; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_2_2 = _T_240[12:0]; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [13:0] _T_244 = {{1'd0}, _T_211}; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_2_3 = _T_244[12:0]; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire  signBit_52 = r2udNeg_3[11]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [12:0] _T_246 = {signBit_52,r2udNeg_3}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [12:0] r2udPmNeg_3_0 = _T_246 + _T_199; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_3_1 = _T_246 + _T_203; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_3_2 = _T_246 + _T_207; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_3_3 = _T_246 + _T_211; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire  signBit_60 = r2udNeg_4[11]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [12:0] _T_262 = {signBit_60,r2udNeg_4}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [12:0] r2udPmNeg_4_0 = _T_262 + _T_199; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_4_1 = _T_262 + _T_203; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_4_2 = _T_262 + _T_207; // @[src/main/scala/fudian/FDIV.scala 440:99]
  wire [12:0] r2udPmNeg_4_3 = _T_262 + _T_211; // @[src/main/scala/fudian/FDIV.scala 440:99]
  reg [27:0] udNegReg_0; // @[src/main/scala/fudian/FDIV.scala 447:27]
  reg [27:0] udNegReg_1; // @[src/main/scala/fudian/FDIV.scala 447:27]
  reg [27:0] udNegReg_3; // @[src/main/scala/fudian/FDIV.scala 447:27]
  reg [27:0] udNegReg_4; // @[src/main/scala/fudian/FDIV.scala 447:27]
  reg [9:0] rudPmNegReg_0_0; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_0_1; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_0_2; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_0_3; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_1_0; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_1_1; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_1_2; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_1_3; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_2_0; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_2_1; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_2_2; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_2_3; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_3_0; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_3_1; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_3_2; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_3_3; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_4_0; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_4_1; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_4_2; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [9:0] rudPmNegReg_4_3; // @[src/main/scala/fudian/FDIV.scala 449:30]
  reg [12:0] r2udPmNegReg_0_0; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_0_1; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_0_2; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_0_3; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_1_0; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_1_1; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_1_2; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_1_3; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_2_0; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_2_1; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_2_2; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_2_3; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_3_0; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_3_1; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_3_2; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_3_3; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_4_0; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_4_1; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_4_2; // @[src/main/scala/fudian/FDIV.scala 450:31]
  reg [12:0] r2udPmNegReg_4_3; // @[src/main/scala/fudian/FDIV.scala 450:31]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_5 = qPrevReg[0] ? rudPmNegReg_0_0 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_6 = qPrevReg[1] ? rudPmNegReg_1_0 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_7 = qPrevReg[2] ? rudPmNegReg_2_0 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_8 = qPrevReg[3] ? rudPmNegReg_3_0 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_9 = qPrevReg[4] ? rudPmNegReg_4_0 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_10 = _signs_csa_sel_0_io_in_2_T_5 | _signs_csa_sel_0_io_in_2_T_6; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_11 = _signs_csa_sel_0_io_in_2_T_10 | _signs_csa_sel_0_io_in_2_T_7; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_12 = _signs_csa_sel_0_io_in_2_T_11 | _signs_csa_sel_0_io_in_2_T_8; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_14 = qPrevReg[0] ? rudPmNegReg_0_1 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_15 = qPrevReg[1] ? rudPmNegReg_1_1 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_16 = qPrevReg[2] ? rudPmNegReg_2_1 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_17 = qPrevReg[3] ? rudPmNegReg_3_1 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_18 = qPrevReg[4] ? rudPmNegReg_4_1 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_19 = _signs_csa_sel_0_io_in_2_T_14 | _signs_csa_sel_0_io_in_2_T_15; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_20 = _signs_csa_sel_0_io_in_2_T_19 | _signs_csa_sel_0_io_in_2_T_16; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_21 = _signs_csa_sel_0_io_in_2_T_20 | _signs_csa_sel_0_io_in_2_T_17; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_23 = qPrevReg[0] ? rudPmNegReg_0_2 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_24 = qPrevReg[1] ? rudPmNegReg_1_2 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_25 = qPrevReg[2] ? rudPmNegReg_2_2 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_26 = qPrevReg[3] ? rudPmNegReg_3_2 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_27 = qPrevReg[4] ? rudPmNegReg_4_2 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_28 = _signs_csa_sel_0_io_in_2_T_23 | _signs_csa_sel_0_io_in_2_T_24; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_29 = _signs_csa_sel_0_io_in_2_T_28 | _signs_csa_sel_0_io_in_2_T_25; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_30 = _signs_csa_sel_0_io_in_2_T_29 | _signs_csa_sel_0_io_in_2_T_26; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_32 = qPrevReg[0] ? rudPmNegReg_0_3 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_33 = qPrevReg[1] ? rudPmNegReg_1_3 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_34 = qPrevReg[2] ? rudPmNegReg_2_3 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_35 = qPrevReg[3] ? rudPmNegReg_3_3 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_36 = qPrevReg[4] ? rudPmNegReg_4_3 : 10'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_37 = _signs_csa_sel_0_io_in_2_T_32 | _signs_csa_sel_0_io_in_2_T_33; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_38 = _signs_csa_sel_0_io_in_2_T_37 | _signs_csa_sel_0_io_in_2_T_34; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [9:0] _signs_csa_sel_0_io_in_2_T_39 = _signs_csa_sel_0_io_in_2_T_38 | _signs_csa_sel_0_io_in_2_T_35; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [29:0] _csa_sel_wide_1_io_in_0_T = {wsReg, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 464:30]
  wire [29:0] _csa_sel_wide_1_io_in_1_T = {wcReg, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 465:30]
  wire [27:0] _csa_sel_wide_1_io_in_2_T_5 = qPrevReg[0] ? udNegReg_0 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_1_io_in_2_T_6 = qPrevReg[1] ? udNegReg_1 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_1_io_in_2_T_8 = qPrevReg[3] ? udNegReg_3 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_1_io_in_2_T_9 = qPrevReg[4] ? udNegReg_4 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_1_io_in_2_T_10 = _csa_sel_wide_1_io_in_2_T_5 | _csa_sel_wide_1_io_in_2_T_6; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_1_io_in_2_T_12 = _csa_sel_wide_1_io_in_2_T_10 | _csa_sel_wide_1_io_in_2_T_8; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_1_io_in_2_T_13 = _csa_sel_wide_1_io_in_2_T_12 | _csa_sel_wide_1_io_in_2_T_9; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [29:0] _csa_sel_wide_1_io_in_2_T_14 = {_csa_sel_wide_1_io_in_2_T_13, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 466:56]
  wire [29:0] _csa_sel_wide_2_io_in_0_T = {csa_sel_wide_1_io_out_0, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 467:43]
  wire [29:0] _csa_sel_wide_2_io_in_1_T_2 = {_wcIter_T[27:0], 2'h0}; // @[src/main/scala/fudian/FDIV.scala 468:64]
  wire [27:0] _csa_sel_wide_2_io_in_2_T_5 = qNext[0] ? udNegReg_0 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_2_io_in_2_T_6 = qNext[1] ? udNegReg_1 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_2_io_in_2_T_8 = qNext[3] ? udNegReg_3 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_2_io_in_2_T_9 = qNext[4] ? udNegReg_4 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_2_io_in_2_T_10 = _csa_sel_wide_2_io_in_2_T_5 | _csa_sel_wide_2_io_in_2_T_6; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_2_io_in_2_T_12 = _csa_sel_wide_2_io_in_2_T_10 | _csa_sel_wide_2_io_in_2_T_8; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _csa_sel_wide_2_io_in_2_T_13 = _csa_sel_wide_2_io_in_2_T_12 | _csa_sel_wide_2_io_in_2_T_9; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [29:0] _csa_sel_wide_2_io_in_2_T_14 = {_csa_sel_wide_2_io_in_2_T_13, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 469:53]
  wire  csa_spec_0_io_in_2_signBit = udNegReg_0[26]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [2:0] _csa_spec_0_io_in_2_T_2 = csa_spec_0_io_in_2_signBit ? 3'h7 : 3'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [13:0] _signs2_csa_spec_0_0_io_in_1_T = {csa_spec_0_io_out_1, 1'h0}; // @[src/main/scala/fudian/FDIV.scala 483:40]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_5 = qPrevReg[0] ? r2udPmNegReg_0_0 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_6 = qPrevReg[1] ? r2udPmNegReg_1_0 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_7 = qPrevReg[2] ? r2udPmNegReg_2_0 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_8 = qPrevReg[3] ? r2udPmNegReg_3_0 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_9 = qPrevReg[4] ? r2udPmNegReg_4_0 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_10 = _signs2_csa_spec_0_0_io_in_2_T_5 | _signs2_csa_spec_0_0_io_in_2_T_6; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_11 = _signs2_csa_spec_0_0_io_in_2_T_10 | _signs2_csa_spec_0_0_io_in_2_T_7; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_12 = _signs2_csa_spec_0_0_io_in_2_T_11 | _signs2_csa_spec_0_0_io_in_2_T_8; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_14 = qPrevReg[0] ? r2udPmNegReg_0_1 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_15 = qPrevReg[1] ? r2udPmNegReg_1_1 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_16 = qPrevReg[2] ? r2udPmNegReg_2_1 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_17 = qPrevReg[3] ? r2udPmNegReg_3_1 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_18 = qPrevReg[4] ? r2udPmNegReg_4_1 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_19 = _signs2_csa_spec_0_0_io_in_2_T_14 | _signs2_csa_spec_0_0_io_in_2_T_15; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_20 = _signs2_csa_spec_0_0_io_in_2_T_19 | _signs2_csa_spec_0_0_io_in_2_T_16; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_21 = _signs2_csa_spec_0_0_io_in_2_T_20 | _signs2_csa_spec_0_0_io_in_2_T_17; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_23 = qPrevReg[0] ? r2udPmNegReg_0_2 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_24 = qPrevReg[1] ? r2udPmNegReg_1_2 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_25 = qPrevReg[2] ? r2udPmNegReg_2_2 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_26 = qPrevReg[3] ? r2udPmNegReg_3_2 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_27 = qPrevReg[4] ? r2udPmNegReg_4_2 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_28 = _signs2_csa_spec_0_0_io_in_2_T_23 | _signs2_csa_spec_0_0_io_in_2_T_24; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_29 = _signs2_csa_spec_0_0_io_in_2_T_28 | _signs2_csa_spec_0_0_io_in_2_T_25; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_30 = _signs2_csa_spec_0_0_io_in_2_T_29 | _signs2_csa_spec_0_0_io_in_2_T_26; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_32 = qPrevReg[0] ? r2udPmNegReg_0_3 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_33 = qPrevReg[1] ? r2udPmNegReg_1_3 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_34 = qPrevReg[2] ? r2udPmNegReg_2_3 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_35 = qPrevReg[3] ? r2udPmNegReg_3_3 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_36 = qPrevReg[4] ? r2udPmNegReg_4_3 : 13'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_37 = _signs2_csa_spec_0_0_io_in_2_T_32 | _signs2_csa_spec_0_0_io_in_2_T_33; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_38 = _signs2_csa_spec_0_0_io_in_2_T_37 | _signs2_csa_spec_0_0_io_in_2_T_34; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [12:0] _signs2_csa_spec_0_0_io_in_2_T_39 = _signs2_csa_spec_0_0_io_in_2_T_38 | _signs2_csa_spec_0_0_io_in_2_T_35; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire  csa_spec_1_io_in_2_signBit = udNegReg_1[26]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [2:0] _csa_spec_1_io_in_2_T_2 = csa_spec_1_io_in_2_signBit ? 3'h7 : 3'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [13:0] _signs2_csa_spec_1_0_io_in_1_T = {csa_spec_1_io_out_1, 1'h0}; // @[src/main/scala/fudian/FDIV.scala 483:40]
  wire [13:0] _signs2_csa_spec_2_0_io_in_1_T = {csa_spec_2_io_out_1, 1'h0}; // @[src/main/scala/fudian/FDIV.scala 483:40]
  wire  csa_spec_3_io_in_2_signBit = udNegReg_3[26]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [2:0] _csa_spec_3_io_in_2_T_2 = csa_spec_3_io_in_2_signBit ? 3'h7 : 3'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [13:0] _signs2_csa_spec_3_0_io_in_1_T = {csa_spec_3_io_out_1, 1'h0}; // @[src/main/scala/fudian/FDIV.scala 483:40]
  wire  csa_spec_4_io_in_2_signBit = udNegReg_4[26]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [2:0] _csa_spec_4_io_in_2_T_2 = csa_spec_4_io_in_2_signBit ? 3'h7 : 3'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [13:0] _signs2_csa_spec_4_0_io_in_1_T = {csa_spec_4_io_out_1, 1'h0}; // @[src/main/scala/fudian/FDIV.scala 483:40]
  CSA3_2 signs_csa_sel_0 ( // @[src/main/scala/fudian/FDIV.scala 454:21]
    .io_in_0(signs_csa_sel_0_io_in_0),
    .io_in_1(signs_csa_sel_0_io_in_1),
    .io_in_2(signs_csa_sel_0_io_in_2),
    .io_out_0(signs_csa_sel_0_io_out_0),
    .io_out_1(signs_csa_sel_0_io_out_1)
  );
  CSA3_2 signs_csa_sel_1 ( // @[src/main/scala/fudian/FDIV.scala 454:21]
    .io_in_0(signs_csa_sel_1_io_in_0),
    .io_in_1(signs_csa_sel_1_io_in_1),
    .io_in_2(signs_csa_sel_1_io_in_2),
    .io_out_0(signs_csa_sel_1_io_out_0),
    .io_out_1(signs_csa_sel_1_io_out_1)
  );
  CSA3_2 signs_csa_sel_2 ( // @[src/main/scala/fudian/FDIV.scala 454:21]
    .io_in_0(signs_csa_sel_2_io_in_0),
    .io_in_1(signs_csa_sel_2_io_in_1),
    .io_in_2(signs_csa_sel_2_io_in_2),
    .io_out_0(signs_csa_sel_2_io_out_0),
    .io_out_1(signs_csa_sel_2_io_out_1)
  );
  CSA3_2 signs_csa_sel_3 ( // @[src/main/scala/fudian/FDIV.scala 454:21]
    .io_in_0(signs_csa_sel_3_io_in_0),
    .io_in_1(signs_csa_sel_3_io_in_1),
    .io_in_2(signs_csa_sel_3_io_in_2),
    .io_out_0(signs_csa_sel_3_io_out_0),
    .io_out_1(signs_csa_sel_3_io_out_1)
  );
  CSA3_2_4 csa_sel_wide_1 ( // @[src/main/scala/fudian/FDIV.scala 462:24]
    .io_in_0(csa_sel_wide_1_io_in_0),
    .io_in_1(csa_sel_wide_1_io_in_1),
    .io_in_2(csa_sel_wide_1_io_in_2),
    .io_out_0(csa_sel_wide_1_io_out_0),
    .io_out_1(csa_sel_wide_1_io_out_1)
  );
  CSA3_2_4 csa_sel_wide_2 ( // @[src/main/scala/fudian/FDIV.scala 463:24]
    .io_in_0(csa_sel_wide_2_io_in_0),
    .io_in_1(csa_sel_wide_2_io_in_1),
    .io_in_2(csa_sel_wide_2_io_in_2),
    .io_out_0(csa_sel_wide_2_io_out_0),
    .io_out_1(csa_sel_wide_2_io_out_1)
  );
  CSA3_2_6 csa_spec_0 ( // @[src/main/scala/fudian/FDIV.scala 476:22]
    .io_in_0(csa_spec_0_io_in_0),
    .io_in_1(csa_spec_0_io_in_1),
    .io_in_2(csa_spec_0_io_in_2),
    .io_out_0(csa_spec_0_io_out_0),
    .io_out_1(csa_spec_0_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_0_0 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_0_0_io_in_0),
    .io_in_1(signs2_csa_spec_0_0_io_in_1),
    .io_in_2(signs2_csa_spec_0_0_io_in_2),
    .io_out_0(signs2_csa_spec_0_0_io_out_0),
    .io_out_1(signs2_csa_spec_0_0_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_0_1 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_0_1_io_in_0),
    .io_in_1(signs2_csa_spec_0_1_io_in_1),
    .io_in_2(signs2_csa_spec_0_1_io_in_2),
    .io_out_0(signs2_csa_spec_0_1_io_out_0),
    .io_out_1(signs2_csa_spec_0_1_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_0_2 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_0_2_io_in_0),
    .io_in_1(signs2_csa_spec_0_2_io_in_1),
    .io_in_2(signs2_csa_spec_0_2_io_in_2),
    .io_out_0(signs2_csa_spec_0_2_io_out_0),
    .io_out_1(signs2_csa_spec_0_2_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_0_3 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_0_3_io_in_0),
    .io_in_1(signs2_csa_spec_0_3_io_in_1),
    .io_in_2(signs2_csa_spec_0_3_io_in_2),
    .io_out_0(signs2_csa_spec_0_3_io_out_0),
    .io_out_1(signs2_csa_spec_0_3_io_out_1)
  );
  CSA3_2_6 csa_spec_1 ( // @[src/main/scala/fudian/FDIV.scala 476:22]
    .io_in_0(csa_spec_1_io_in_0),
    .io_in_1(csa_spec_1_io_in_1),
    .io_in_2(csa_spec_1_io_in_2),
    .io_out_0(csa_spec_1_io_out_0),
    .io_out_1(csa_spec_1_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_1_0 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_1_0_io_in_0),
    .io_in_1(signs2_csa_spec_1_0_io_in_1),
    .io_in_2(signs2_csa_spec_1_0_io_in_2),
    .io_out_0(signs2_csa_spec_1_0_io_out_0),
    .io_out_1(signs2_csa_spec_1_0_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_1_1 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_1_1_io_in_0),
    .io_in_1(signs2_csa_spec_1_1_io_in_1),
    .io_in_2(signs2_csa_spec_1_1_io_in_2),
    .io_out_0(signs2_csa_spec_1_1_io_out_0),
    .io_out_1(signs2_csa_spec_1_1_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_1_2 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_1_2_io_in_0),
    .io_in_1(signs2_csa_spec_1_2_io_in_1),
    .io_in_2(signs2_csa_spec_1_2_io_in_2),
    .io_out_0(signs2_csa_spec_1_2_io_out_0),
    .io_out_1(signs2_csa_spec_1_2_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_1_3 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_1_3_io_in_0),
    .io_in_1(signs2_csa_spec_1_3_io_in_1),
    .io_in_2(signs2_csa_spec_1_3_io_in_2),
    .io_out_0(signs2_csa_spec_1_3_io_out_0),
    .io_out_1(signs2_csa_spec_1_3_io_out_1)
  );
  CSA3_2_6 csa_spec_2 ( // @[src/main/scala/fudian/FDIV.scala 476:22]
    .io_in_0(csa_spec_2_io_in_0),
    .io_in_1(csa_spec_2_io_in_1),
    .io_in_2(csa_spec_2_io_in_2),
    .io_out_0(csa_spec_2_io_out_0),
    .io_out_1(csa_spec_2_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_2_0 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_2_0_io_in_0),
    .io_in_1(signs2_csa_spec_2_0_io_in_1),
    .io_in_2(signs2_csa_spec_2_0_io_in_2),
    .io_out_0(signs2_csa_spec_2_0_io_out_0),
    .io_out_1(signs2_csa_spec_2_0_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_2_1 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_2_1_io_in_0),
    .io_in_1(signs2_csa_spec_2_1_io_in_1),
    .io_in_2(signs2_csa_spec_2_1_io_in_2),
    .io_out_0(signs2_csa_spec_2_1_io_out_0),
    .io_out_1(signs2_csa_spec_2_1_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_2_2 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_2_2_io_in_0),
    .io_in_1(signs2_csa_spec_2_2_io_in_1),
    .io_in_2(signs2_csa_spec_2_2_io_in_2),
    .io_out_0(signs2_csa_spec_2_2_io_out_0),
    .io_out_1(signs2_csa_spec_2_2_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_2_3 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_2_3_io_in_0),
    .io_in_1(signs2_csa_spec_2_3_io_in_1),
    .io_in_2(signs2_csa_spec_2_3_io_in_2),
    .io_out_0(signs2_csa_spec_2_3_io_out_0),
    .io_out_1(signs2_csa_spec_2_3_io_out_1)
  );
  CSA3_2_6 csa_spec_3 ( // @[src/main/scala/fudian/FDIV.scala 476:22]
    .io_in_0(csa_spec_3_io_in_0),
    .io_in_1(csa_spec_3_io_in_1),
    .io_in_2(csa_spec_3_io_in_2),
    .io_out_0(csa_spec_3_io_out_0),
    .io_out_1(csa_spec_3_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_3_0 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_3_0_io_in_0),
    .io_in_1(signs2_csa_spec_3_0_io_in_1),
    .io_in_2(signs2_csa_spec_3_0_io_in_2),
    .io_out_0(signs2_csa_spec_3_0_io_out_0),
    .io_out_1(signs2_csa_spec_3_0_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_3_1 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_3_1_io_in_0),
    .io_in_1(signs2_csa_spec_3_1_io_in_1),
    .io_in_2(signs2_csa_spec_3_1_io_in_2),
    .io_out_0(signs2_csa_spec_3_1_io_out_0),
    .io_out_1(signs2_csa_spec_3_1_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_3_2 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_3_2_io_in_0),
    .io_in_1(signs2_csa_spec_3_2_io_in_1),
    .io_in_2(signs2_csa_spec_3_2_io_in_2),
    .io_out_0(signs2_csa_spec_3_2_io_out_0),
    .io_out_1(signs2_csa_spec_3_2_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_3_3 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_3_3_io_in_0),
    .io_in_1(signs2_csa_spec_3_3_io_in_1),
    .io_in_2(signs2_csa_spec_3_3_io_in_2),
    .io_out_0(signs2_csa_spec_3_3_io_out_0),
    .io_out_1(signs2_csa_spec_3_3_io_out_1)
  );
  CSA3_2_6 csa_spec_4 ( // @[src/main/scala/fudian/FDIV.scala 476:22]
    .io_in_0(csa_spec_4_io_in_0),
    .io_in_1(csa_spec_4_io_in_1),
    .io_in_2(csa_spec_4_io_in_2),
    .io_out_0(csa_spec_4_io_out_0),
    .io_out_1(csa_spec_4_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_4_0 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_4_0_io_in_0),
    .io_in_1(signs2_csa_spec_4_0_io_in_1),
    .io_in_2(signs2_csa_spec_4_0_io_in_2),
    .io_out_0(signs2_csa_spec_4_0_io_out_0),
    .io_out_1(signs2_csa_spec_4_0_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_4_1 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_4_1_io_in_0),
    .io_in_1(signs2_csa_spec_4_1_io_in_1),
    .io_in_2(signs2_csa_spec_4_1_io_in_2),
    .io_out_0(signs2_csa_spec_4_1_io_out_0),
    .io_out_1(signs2_csa_spec_4_1_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_4_2 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_4_2_io_in_0),
    .io_in_1(signs2_csa_spec_4_2_io_in_1),
    .io_in_2(signs2_csa_spec_4_2_io_in_2),
    .io_out_0(signs2_csa_spec_4_2_io_out_0),
    .io_out_1(signs2_csa_spec_4_2_io_out_1)
  );
  CSA3_2_6 signs2_csa_spec_4_3 ( // @[src/main/scala/fudian/FDIV.scala 481:24]
    .io_in_0(signs2_csa_spec_4_3_io_in_0),
    .io_in_1(signs2_csa_spec_4_3_io_in_1),
    .io_in_2(signs2_csa_spec_4_3_io_in_2),
    .io_out_0(signs2_csa_spec_4_3_io_out_0),
    .io_out_1(signs2_csa_spec_4_3_io_out_1)
  );
  assign io_rem = wsReg + wcReg; // @[src/main/scala/fudian/FDIV.scala 507:19]
  assign io_quot = quotIterReg; // @[src/main/scala/fudian/FDIV.scala 508:11]
  assign io_quotM1 = quotM1IterReg; // @[src/main/scala/fudian/FDIV.scala 509:13]
  assign signs_csa_sel_0_io_in_0 = wsReg[27:18]; // @[src/main/scala/fudian/FDIV.scala 444:16]
  assign signs_csa_sel_0_io_in_1 = wcReg[27:18]; // @[src/main/scala/fudian/FDIV.scala 445:16]
  assign signs_csa_sel_0_io_in_2 = _signs_csa_sel_0_io_in_2_T_12 | _signs_csa_sel_0_io_in_2_T_9; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs_csa_sel_1_io_in_0 = wsReg[27:18]; // @[src/main/scala/fudian/FDIV.scala 444:16]
  assign signs_csa_sel_1_io_in_1 = wcReg[27:18]; // @[src/main/scala/fudian/FDIV.scala 445:16]
  assign signs_csa_sel_1_io_in_2 = _signs_csa_sel_0_io_in_2_T_21 | _signs_csa_sel_0_io_in_2_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs_csa_sel_2_io_in_0 = wsReg[27:18]; // @[src/main/scala/fudian/FDIV.scala 444:16]
  assign signs_csa_sel_2_io_in_1 = wcReg[27:18]; // @[src/main/scala/fudian/FDIV.scala 445:16]
  assign signs_csa_sel_2_io_in_2 = _signs_csa_sel_0_io_in_2_T_30 | _signs_csa_sel_0_io_in_2_T_27; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs_csa_sel_3_io_in_0 = wsReg[27:18]; // @[src/main/scala/fudian/FDIV.scala 444:16]
  assign signs_csa_sel_3_io_in_1 = wcReg[27:18]; // @[src/main/scala/fudian/FDIV.scala 445:16]
  assign signs_csa_sel_3_io_in_2 = _signs_csa_sel_0_io_in_2_T_39 | _signs_csa_sel_0_io_in_2_T_36; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign csa_sel_wide_1_io_in_0 = _csa_sel_wide_1_io_in_0_T[27:0]; // @[src/main/scala/fudian/FDIV.scala 464:21]
  assign csa_sel_wide_1_io_in_1 = _csa_sel_wide_1_io_in_1_T[27:0]; // @[src/main/scala/fudian/FDIV.scala 465:21]
  assign csa_sel_wide_1_io_in_2 = _csa_sel_wide_1_io_in_2_T_14[27:0]; // @[src/main/scala/fudian/FDIV.scala 466:21]
  assign csa_sel_wide_2_io_in_0 = _csa_sel_wide_2_io_in_0_T[27:0]; // @[src/main/scala/fudian/FDIV.scala 467:21]
  assign csa_sel_wide_2_io_in_1 = _csa_sel_wide_2_io_in_1_T_2[27:0]; // @[src/main/scala/fudian/FDIV.scala 468:21]
  assign csa_sel_wide_2_io_in_2 = _csa_sel_wide_2_io_in_2_T_14[27:0]; // @[src/main/scala/fudian/FDIV.scala 469:21]
  assign csa_spec_0_io_in_0 = wsReg[27:15]; // @[src/main/scala/fudian/FDIV.scala 441:16]
  assign csa_spec_0_io_in_1 = wcReg[27:15]; // @[src/main/scala/fudian/FDIV.scala 442:16]
  assign csa_spec_0_io_in_2 = {_csa_spec_0_io_in_2_T_2,udNegReg_0[26:17]}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  assign signs2_csa_spec_0_0_io_in_0 = csa_spec_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_0_0_io_in_1 = _signs2_csa_spec_0_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_0_0_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_12 | _signs2_csa_spec_0_0_io_in_2_T_9; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_0_1_io_in_0 = csa_spec_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_0_1_io_in_1 = _signs2_csa_spec_0_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_0_1_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_21 | _signs2_csa_spec_0_0_io_in_2_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_0_2_io_in_0 = csa_spec_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_0_2_io_in_1 = _signs2_csa_spec_0_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_0_2_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_30 | _signs2_csa_spec_0_0_io_in_2_T_27; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_0_3_io_in_0 = csa_spec_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_0_3_io_in_1 = _signs2_csa_spec_0_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_0_3_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_39 | _signs2_csa_spec_0_0_io_in_2_T_36; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign csa_spec_1_io_in_0 = wsReg[27:15]; // @[src/main/scala/fudian/FDIV.scala 441:16]
  assign csa_spec_1_io_in_1 = wcReg[27:15]; // @[src/main/scala/fudian/FDIV.scala 442:16]
  assign csa_spec_1_io_in_2 = {_csa_spec_1_io_in_2_T_2,udNegReg_1[26:17]}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  assign signs2_csa_spec_1_0_io_in_0 = csa_spec_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_1_0_io_in_1 = _signs2_csa_spec_1_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_1_0_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_12 | _signs2_csa_spec_0_0_io_in_2_T_9; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_1_1_io_in_0 = csa_spec_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_1_1_io_in_1 = _signs2_csa_spec_1_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_1_1_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_21 | _signs2_csa_spec_0_0_io_in_2_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_1_2_io_in_0 = csa_spec_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_1_2_io_in_1 = _signs2_csa_spec_1_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_1_2_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_30 | _signs2_csa_spec_0_0_io_in_2_T_27; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_1_3_io_in_0 = csa_spec_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_1_3_io_in_1 = _signs2_csa_spec_1_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_1_3_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_39 | _signs2_csa_spec_0_0_io_in_2_T_36; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign csa_spec_2_io_in_0 = wsReg[27:15]; // @[src/main/scala/fudian/FDIV.scala 441:16]
  assign csa_spec_2_io_in_1 = wcReg[27:15]; // @[src/main/scala/fudian/FDIV.scala 442:16]
  assign csa_spec_2_io_in_2 = 13'h0; // @[src/main/scala/fudian/FDIV.scala 131:41]
  assign signs2_csa_spec_2_0_io_in_0 = csa_spec_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_2_0_io_in_1 = _signs2_csa_spec_2_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_2_0_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_12 | _signs2_csa_spec_0_0_io_in_2_T_9; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_2_1_io_in_0 = csa_spec_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_2_1_io_in_1 = _signs2_csa_spec_2_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_2_1_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_21 | _signs2_csa_spec_0_0_io_in_2_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_2_2_io_in_0 = csa_spec_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_2_2_io_in_1 = _signs2_csa_spec_2_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_2_2_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_30 | _signs2_csa_spec_0_0_io_in_2_T_27; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_2_3_io_in_0 = csa_spec_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_2_3_io_in_1 = _signs2_csa_spec_2_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_2_3_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_39 | _signs2_csa_spec_0_0_io_in_2_T_36; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign csa_spec_3_io_in_0 = wsReg[27:15]; // @[src/main/scala/fudian/FDIV.scala 441:16]
  assign csa_spec_3_io_in_1 = wcReg[27:15]; // @[src/main/scala/fudian/FDIV.scala 442:16]
  assign csa_spec_3_io_in_2 = {_csa_spec_3_io_in_2_T_2,udNegReg_3[26:17]}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  assign signs2_csa_spec_3_0_io_in_0 = csa_spec_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_3_0_io_in_1 = _signs2_csa_spec_3_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_3_0_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_12 | _signs2_csa_spec_0_0_io_in_2_T_9; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_3_1_io_in_0 = csa_spec_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_3_1_io_in_1 = _signs2_csa_spec_3_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_3_1_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_21 | _signs2_csa_spec_0_0_io_in_2_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_3_2_io_in_0 = csa_spec_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_3_2_io_in_1 = _signs2_csa_spec_3_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_3_2_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_30 | _signs2_csa_spec_0_0_io_in_2_T_27; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_3_3_io_in_0 = csa_spec_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_3_3_io_in_1 = _signs2_csa_spec_3_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_3_3_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_39 | _signs2_csa_spec_0_0_io_in_2_T_36; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign csa_spec_4_io_in_0 = wsReg[27:15]; // @[src/main/scala/fudian/FDIV.scala 441:16]
  assign csa_spec_4_io_in_1 = wcReg[27:15]; // @[src/main/scala/fudian/FDIV.scala 442:16]
  assign csa_spec_4_io_in_2 = {_csa_spec_4_io_in_2_T_2,udNegReg_4[26:17]}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  assign signs2_csa_spec_4_0_io_in_0 = csa_spec_4_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_4_0_io_in_1 = _signs2_csa_spec_4_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_4_0_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_12 | _signs2_csa_spec_0_0_io_in_2_T_9; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_4_1_io_in_0 = csa_spec_4_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_4_1_io_in_1 = _signs2_csa_spec_4_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_4_1_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_21 | _signs2_csa_spec_0_0_io_in_2_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_4_2_io_in_0 = csa_spec_4_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_4_2_io_in_1 = _signs2_csa_spec_4_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_4_2_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_30 | _signs2_csa_spec_0_0_io_in_2_T_27; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  assign signs2_csa_spec_4_3_io_in_0 = csa_spec_4_io_out_0; // @[src/main/scala/fudian/FDIV.scala 482:21]
  assign signs2_csa_spec_4_3_io_in_1 = _signs2_csa_spec_4_0_io_in_1_T[12:0]; // @[src/main/scala/fudian/FDIV.scala 483:45]
  assign signs2_csa_spec_4_3_io_in_2 = _signs2_csa_spec_0_0_io_in_2_T_39 | _signs2_csa_spec_0_0_io_in_2_T_36; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  always @(posedge clock) begin
    if (io_state[0] | io_state[1]) begin // @[src/main/scala/fudian/FDIV.scala 417:27]
      if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 417:31]
        if (smallerThanM1) begin // @[src/main/scala/fudian/FDIV.scala 382:18]
          qPrevReg <= 8'h4;
        end else if (smallerThanM2) begin // @[src/main/scala/fudian/FDIV.scala 382:55]
          qPrevReg <= 8'h8;
        end else begin
          qPrevReg <= 8'h10;
        end
      end else begin
        qPrevReg <= {{3'd0}, qNext2};
      end
    end
    if (_qPrevReg_T_4) begin // @[src/main/scala/fudian/FDIV.scala 418:24]
      if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 418:28]
        if (io_sigCmp) begin // @[src/main/scala/fudian/FDIV.scala 374:19]
          wsReg <= _wsInit_T;
        end else begin
          wsReg <= _wsInit_T_1;
        end
      end else if (io_lastIterDoHalf) begin // @[src/main/scala/fudian/FDIV.scala 470:16]
        wsReg <= csa_sel_wide_1_io_out_0;
      end else begin
        wsReg <= csa_sel_wide_2_io_out_0;
      end
    end
    if (_qPrevReg_T_4) begin // @[src/main/scala/fudian/FDIV.scala 419:24]
      if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 419:28]
        wcReg <= 28'h0;
      end else if (io_lastIterDoHalf) begin // @[src/main/scala/fudian/FDIV.scala 471:16]
        wcReg <= _wcIter_T[27:0];
      end else begin
        wcReg <= _wcIter_T_2[27:0];
      end
    end
    if (_qPrevReg_T_4) begin // @[src/main/scala/fudian/FDIV.scala 420:30]
      if (io_state[1]) begin // @[src/main/scala/fudian/FDIV.scala 504:18]
        if (io_lastIterDoHalf) begin // @[src/main/scala/fudian/FDIV.scala 501:22]
          quotIterReg <= quotHalfIter;
        end else begin
          quotIterReg <= quotIterNext_quotNext[25:0];
        end
      end else begin
        quotIterReg <= 26'h0;
      end
    end
    if (_qPrevReg_T_4) begin // @[src/main/scala/fudian/FDIV.scala 421:32]
      if (io_state[1]) begin // @[src/main/scala/fudian/FDIV.scala 505:20]
        if (io_lastIterDoHalf) begin // @[src/main/scala/fudian/FDIV.scala 502:24]
          quotM1IterReg <= quotM1HalfIter;
        end else begin
          quotM1IterReg <= quotM1IterNext_quotM1Next[25:0];
        end
      end else begin
        quotM1IterReg <= 26'h0;
      end
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 447:27]
      udNegReg_0 <= udNeg_0; // @[src/main/scala/fudian/FDIV.scala 447:27]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 447:27]
      udNegReg_1 <= udNeg_1; // @[src/main/scala/fudian/FDIV.scala 447:27]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 447:27]
      udNegReg_3 <= udNeg_3; // @[src/main/scala/fudian/FDIV.scala 447:27]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 447:27]
      udNegReg_4 <= udNeg_4; // @[src/main/scala/fudian/FDIV.scala 447:27]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_0_0 <= rudPmNeg_0_0; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_0_1 <= rudPmNeg_0_1; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_0_2 <= rudPmNeg_0_2; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_0_3 <= rudPmNeg_0_3; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_1_0 <= rudPmNeg_1_0; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_1_1 <= rudPmNeg_1_1; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_1_2 <= rudPmNeg_1_2; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_1_3 <= rudPmNeg_1_3; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_2_0 <= rudPmNeg_2_0; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_2_1 <= rudPmNeg_2_1; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_2_2 <= rudPmNeg_2_2; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_2_3 <= rudPmNeg_2_3; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_3_0 <= rudPmNeg_3_0; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_3_1 <= rudPmNeg_3_1; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_3_2 <= rudPmNeg_3_2; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_3_3 <= rudPmNeg_3_3; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_4_0 <= rudPmNeg_4_0; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_4_1 <= rudPmNeg_4_1; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_4_2 <= rudPmNeg_4_2; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 449:30]
      rudPmNegReg_4_3 <= rudPmNeg_4_3; // @[src/main/scala/fudian/FDIV.scala 449:30]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_0_0 <= r2udPmNeg_0_0; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_0_1 <= r2udPmNeg_0_1; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_0_2 <= r2udPmNeg_0_2; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_0_3 <= r2udPmNeg_0_3; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_1_0 <= r2udPmNeg_1_0; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_1_1 <= r2udPmNeg_1_1; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_1_2 <= r2udPmNeg_1_2; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_1_3 <= r2udPmNeg_1_3; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_2_0 <= r2udPmNeg_2_0; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_2_1 <= r2udPmNeg_2_1; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_2_2 <= r2udPmNeg_2_2; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_2_3 <= r2udPmNeg_2_3; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_3_0 <= r2udPmNeg_3_0; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_3_1 <= r2udPmNeg_3_1; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_3_2 <= r2udPmNeg_3_2; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_3_3 <= r2udPmNeg_3_3; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_4_0 <= r2udPmNeg_4_0; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_4_1 <= r2udPmNeg_4_1; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_4_2 <= r2udPmNeg_4_2; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
    if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 450:31]
      r2udPmNegReg_4_3 <= r2udPmNeg_4_3; // @[src/main/scala/fudian/FDIV.scala 450:31]
    end
  end
// Register and memory initialization
`ifdef RANDOMIZE_GARBAGE_ASSIGN
`define RANDOMIZE
`endif
`ifdef RANDOMIZE_INVALID_ASSIGN
`define RANDOMIZE
`endif
`ifdef RANDOMIZE_REG_INIT
`define RANDOMIZE
`endif
`ifdef RANDOMIZE_MEM_INIT
`define RANDOMIZE
`endif
`ifndef RANDOM
`define RANDOM $random
`endif
`ifdef RANDOMIZE_MEM_INIT
  integer initvar;
`endif
`ifndef SYNTHESIS
`ifdef FIRRTL_BEFORE_INITIAL
`FIRRTL_BEFORE_INITIAL
`endif
initial begin
  `ifdef RANDOMIZE
    `ifdef INIT_RANDOM
      `INIT_RANDOM
    `endif
    `ifndef VERILATOR
      `ifdef RANDOMIZE_DELAY
        #`RANDOMIZE_DELAY begin end
      `else
        #0.002 begin end
      `endif
    `endif
`ifdef RANDOMIZE_REG_INIT
  _RAND_0 = {1{`RANDOM}};
  qPrevReg = _RAND_0[7:0];
  _RAND_1 = {1{`RANDOM}};
  wsReg = _RAND_1[27:0];
  _RAND_2 = {1{`RANDOM}};
  wcReg = _RAND_2[27:0];
  _RAND_3 = {1{`RANDOM}};
  quotIterReg = _RAND_3[25:0];
  _RAND_4 = {1{`RANDOM}};
  quotM1IterReg = _RAND_4[25:0];
  _RAND_5 = {1{`RANDOM}};
  udNegReg_0 = _RAND_5[27:0];
  _RAND_6 = {1{`RANDOM}};
  udNegReg_1 = _RAND_6[27:0];
  _RAND_7 = {1{`RANDOM}};
  udNegReg_3 = _RAND_7[27:0];
  _RAND_8 = {1{`RANDOM}};
  udNegReg_4 = _RAND_8[27:0];
  _RAND_9 = {1{`RANDOM}};
  rudPmNegReg_0_0 = _RAND_9[9:0];
  _RAND_10 = {1{`RANDOM}};
  rudPmNegReg_0_1 = _RAND_10[9:0];
  _RAND_11 = {1{`RANDOM}};
  rudPmNegReg_0_2 = _RAND_11[9:0];
  _RAND_12 = {1{`RANDOM}};
  rudPmNegReg_0_3 = _RAND_12[9:0];
  _RAND_13 = {1{`RANDOM}};
  rudPmNegReg_1_0 = _RAND_13[9:0];
  _RAND_14 = {1{`RANDOM}};
  rudPmNegReg_1_1 = _RAND_14[9:0];
  _RAND_15 = {1{`RANDOM}};
  rudPmNegReg_1_2 = _RAND_15[9:0];
  _RAND_16 = {1{`RANDOM}};
  rudPmNegReg_1_3 = _RAND_16[9:0];
  _RAND_17 = {1{`RANDOM}};
  rudPmNegReg_2_0 = _RAND_17[9:0];
  _RAND_18 = {1{`RANDOM}};
  rudPmNegReg_2_1 = _RAND_18[9:0];
  _RAND_19 = {1{`RANDOM}};
  rudPmNegReg_2_2 = _RAND_19[9:0];
  _RAND_20 = {1{`RANDOM}};
  rudPmNegReg_2_3 = _RAND_20[9:0];
  _RAND_21 = {1{`RANDOM}};
  rudPmNegReg_3_0 = _RAND_21[9:0];
  _RAND_22 = {1{`RANDOM}};
  rudPmNegReg_3_1 = _RAND_22[9:0];
  _RAND_23 = {1{`RANDOM}};
  rudPmNegReg_3_2 = _RAND_23[9:0];
  _RAND_24 = {1{`RANDOM}};
  rudPmNegReg_3_3 = _RAND_24[9:0];
  _RAND_25 = {1{`RANDOM}};
  rudPmNegReg_4_0 = _RAND_25[9:0];
  _RAND_26 = {1{`RANDOM}};
  rudPmNegReg_4_1 = _RAND_26[9:0];
  _RAND_27 = {1{`RANDOM}};
  rudPmNegReg_4_2 = _RAND_27[9:0];
  _RAND_28 = {1{`RANDOM}};
  rudPmNegReg_4_3 = _RAND_28[9:0];
  _RAND_29 = {1{`RANDOM}};
  r2udPmNegReg_0_0 = _RAND_29[12:0];
  _RAND_30 = {1{`RANDOM}};
  r2udPmNegReg_0_1 = _RAND_30[12:0];
  _RAND_31 = {1{`RANDOM}};
  r2udPmNegReg_0_2 = _RAND_31[12:0];
  _RAND_32 = {1{`RANDOM}};
  r2udPmNegReg_0_3 = _RAND_32[12:0];
  _RAND_33 = {1{`RANDOM}};
  r2udPmNegReg_1_0 = _RAND_33[12:0];
  _RAND_34 = {1{`RANDOM}};
  r2udPmNegReg_1_1 = _RAND_34[12:0];
  _RAND_35 = {1{`RANDOM}};
  r2udPmNegReg_1_2 = _RAND_35[12:0];
  _RAND_36 = {1{`RANDOM}};
  r2udPmNegReg_1_3 = _RAND_36[12:0];
  _RAND_37 = {1{`RANDOM}};
  r2udPmNegReg_2_0 = _RAND_37[12:0];
  _RAND_38 = {1{`RANDOM}};
  r2udPmNegReg_2_1 = _RAND_38[12:0];
  _RAND_39 = {1{`RANDOM}};
  r2udPmNegReg_2_2 = _RAND_39[12:0];
  _RAND_40 = {1{`RANDOM}};
  r2udPmNegReg_2_3 = _RAND_40[12:0];
  _RAND_41 = {1{`RANDOM}};
  r2udPmNegReg_3_0 = _RAND_41[12:0];
  _RAND_42 = {1{`RANDOM}};
  r2udPmNegReg_3_1 = _RAND_42[12:0];
  _RAND_43 = {1{`RANDOM}};
  r2udPmNegReg_3_2 = _RAND_43[12:0];
  _RAND_44 = {1{`RANDOM}};
  r2udPmNegReg_3_3 = _RAND_44[12:0];
  _RAND_45 = {1{`RANDOM}};
  r2udPmNegReg_4_0 = _RAND_45[12:0];
  _RAND_46 = {1{`RANDOM}};
  r2udPmNegReg_4_1 = _RAND_46[12:0];
  _RAND_47 = {1{`RANDOM}};
  r2udPmNegReg_4_2 = _RAND_47[12:0];
  _RAND_48 = {1{`RANDOM}};
  r2udPmNegReg_4_3 = _RAND_48[12:0];
`endif // RANDOMIZE_REG_INIT
  `endif // RANDOMIZE
end // initial
`ifdef FIRRTL_AFTER_INITIAL
`FIRRTL_AFTER_INITIAL
`endif
`endif // SYNTHESIS
endmodule
module CSA3_2_31(
  input  [7:0] io_in_0, // @[src/main/scala/fudian/FDIV.scala 669:14]
  input  [7:0] io_in_1, // @[src/main/scala/fudian/FDIV.scala 669:14]
  input  [7:0] io_in_2, // @[src/main/scala/fudian/FDIV.scala 669:14]
  output [7:0] io_out_0, // @[src/main/scala/fudian/FDIV.scala 669:14]
  output [7:0] io_out_1 // @[src/main/scala/fudian/FDIV.scala 669:14]
);
  wire  a = io_in_0[0]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b = io_in_1[0]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin = io_in_2[0]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b = a ^ b; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b = a & b; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum = a_xor_b ^ cin; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout = a_and_b | a_xor_b & cin; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_0 = {cout,sum}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_1 = io_in_0[1]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_1 = io_in_1[1]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_1 = io_in_2[1]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_1 = a_1 ^ b_1; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_1 = a_1 & b_1; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_1 = a_xor_b_1 ^ cin_1; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_1 = a_and_b_1 | a_xor_b_1 & cin_1; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_1 = {cout_1,sum_1}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_2 = io_in_0[2]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_2 = io_in_1[2]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_2 = io_in_2[2]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_2 = a_2 ^ b_2; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_2 = a_2 & b_2; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_2 = a_xor_b_2 ^ cin_2; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_2 = a_and_b_2 | a_xor_b_2 & cin_2; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_2 = {cout_2,sum_2}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_3 = io_in_0[3]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_3 = io_in_1[3]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_3 = io_in_2[3]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_3 = a_3 ^ b_3; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_3 = a_3 & b_3; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_3 = a_xor_b_3 ^ cin_3; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_3 = a_and_b_3 | a_xor_b_3 & cin_3; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_3 = {cout_3,sum_3}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_4 = io_in_0[4]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_4 = io_in_1[4]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_4 = io_in_2[4]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_4 = a_4 ^ b_4; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_4 = a_4 & b_4; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_4 = a_xor_b_4 ^ cin_4; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_4 = a_and_b_4 | a_xor_b_4 & cin_4; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_4 = {cout_4,sum_4}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_5 = io_in_0[5]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_5 = io_in_1[5]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_5 = io_in_2[5]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_5 = a_5 ^ b_5; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_5 = a_5 & b_5; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_5 = a_xor_b_5 ^ cin_5; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_5 = a_and_b_5 | a_xor_b_5 & cin_5; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_5 = {cout_5,sum_5}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_6 = io_in_0[6]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_6 = io_in_1[6]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_6 = io_in_2[6]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_6 = a_6 ^ b_6; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_6 = a_6 & b_6; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_6 = a_xor_b_6 ^ cin_6; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_6 = a_and_b_6 | a_xor_b_6 & cin_6; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_6 = {cout_6,sum_6}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_7 = io_in_0[7]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_7 = io_in_1[7]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_7 = io_in_2[7]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_7 = a_7 ^ b_7; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_7 = a_7 & b_7; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_7 = a_xor_b_7 ^ cin_7; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_7 = a_and_b_7 | a_xor_b_7 & cin_7; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_7 = {cout_7,sum_7}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire [3:0] io_out_0_lo = {temp_3[0],temp_2[0],temp_1[0],temp_0[0]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [3:0] io_out_0_hi = {temp_7[0],temp_6[0],temp_5[0],temp_4[0]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [3:0] io_out_1_lo = {temp_3[1],temp_2[1],temp_1[1],temp_0[1]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [3:0] io_out_1_hi = {temp_7[1],temp_6[1],temp_5[1],temp_4[1]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  assign io_out_0 = {io_out_0_hi,io_out_0_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  assign io_out_1 = {io_out_1_hi,io_out_1_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
endmodule
module CSA3_2_35(
  input  [26:0] io_in_0, // @[src/main/scala/fudian/FDIV.scala 669:14]
  input  [26:0] io_in_1, // @[src/main/scala/fudian/FDIV.scala 669:14]
  input  [26:0] io_in_2, // @[src/main/scala/fudian/FDIV.scala 669:14]
  output [26:0] io_out_0, // @[src/main/scala/fudian/FDIV.scala 669:14]
  output [26:0] io_out_1 // @[src/main/scala/fudian/FDIV.scala 669:14]
);
  wire  a = io_in_0[0]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b = io_in_1[0]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin = io_in_2[0]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b = a ^ b; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b = a & b; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum = a_xor_b ^ cin; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout = a_and_b | a_xor_b & cin; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_0 = {cout,sum}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_1 = io_in_0[1]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_1 = io_in_1[1]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_1 = io_in_2[1]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_1 = a_1 ^ b_1; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_1 = a_1 & b_1; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_1 = a_xor_b_1 ^ cin_1; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_1 = a_and_b_1 | a_xor_b_1 & cin_1; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_1 = {cout_1,sum_1}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_2 = io_in_0[2]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_2 = io_in_1[2]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_2 = io_in_2[2]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_2 = a_2 ^ b_2; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_2 = a_2 & b_2; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_2 = a_xor_b_2 ^ cin_2; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_2 = a_and_b_2 | a_xor_b_2 & cin_2; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_2 = {cout_2,sum_2}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_3 = io_in_0[3]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_3 = io_in_1[3]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_3 = io_in_2[3]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_3 = a_3 ^ b_3; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_3 = a_3 & b_3; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_3 = a_xor_b_3 ^ cin_3; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_3 = a_and_b_3 | a_xor_b_3 & cin_3; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_3 = {cout_3,sum_3}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_4 = io_in_0[4]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_4 = io_in_1[4]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_4 = io_in_2[4]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_4 = a_4 ^ b_4; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_4 = a_4 & b_4; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_4 = a_xor_b_4 ^ cin_4; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_4 = a_and_b_4 | a_xor_b_4 & cin_4; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_4 = {cout_4,sum_4}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_5 = io_in_0[5]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_5 = io_in_1[5]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_5 = io_in_2[5]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_5 = a_5 ^ b_5; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_5 = a_5 & b_5; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_5 = a_xor_b_5 ^ cin_5; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_5 = a_and_b_5 | a_xor_b_5 & cin_5; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_5 = {cout_5,sum_5}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_6 = io_in_0[6]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_6 = io_in_1[6]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_6 = io_in_2[6]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_6 = a_6 ^ b_6; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_6 = a_6 & b_6; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_6 = a_xor_b_6 ^ cin_6; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_6 = a_and_b_6 | a_xor_b_6 & cin_6; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_6 = {cout_6,sum_6}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_7 = io_in_0[7]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_7 = io_in_1[7]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_7 = io_in_2[7]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_7 = a_7 ^ b_7; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_7 = a_7 & b_7; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_7 = a_xor_b_7 ^ cin_7; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_7 = a_and_b_7 | a_xor_b_7 & cin_7; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_7 = {cout_7,sum_7}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_8 = io_in_0[8]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_8 = io_in_1[8]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_8 = io_in_2[8]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_8 = a_8 ^ b_8; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_8 = a_8 & b_8; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_8 = a_xor_b_8 ^ cin_8; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_8 = a_and_b_8 | a_xor_b_8 & cin_8; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_8 = {cout_8,sum_8}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_9 = io_in_0[9]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_9 = io_in_1[9]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_9 = io_in_2[9]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_9 = a_9 ^ b_9; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_9 = a_9 & b_9; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_9 = a_xor_b_9 ^ cin_9; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_9 = a_and_b_9 | a_xor_b_9 & cin_9; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_9 = {cout_9,sum_9}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_10 = io_in_0[10]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_10 = io_in_1[10]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_10 = io_in_2[10]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_10 = a_10 ^ b_10; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_10 = a_10 & b_10; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_10 = a_xor_b_10 ^ cin_10; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_10 = a_and_b_10 | a_xor_b_10 & cin_10; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_10 = {cout_10,sum_10}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_11 = io_in_0[11]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_11 = io_in_1[11]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_11 = io_in_2[11]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_11 = a_11 ^ b_11; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_11 = a_11 & b_11; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_11 = a_xor_b_11 ^ cin_11; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_11 = a_and_b_11 | a_xor_b_11 & cin_11; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_11 = {cout_11,sum_11}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_12 = io_in_0[12]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_12 = io_in_1[12]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_12 = io_in_2[12]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_12 = a_12 ^ b_12; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_12 = a_12 & b_12; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_12 = a_xor_b_12 ^ cin_12; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_12 = a_and_b_12 | a_xor_b_12 & cin_12; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_12 = {cout_12,sum_12}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_13 = io_in_0[13]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_13 = io_in_1[13]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_13 = io_in_2[13]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_13 = a_13 ^ b_13; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_13 = a_13 & b_13; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_13 = a_xor_b_13 ^ cin_13; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_13 = a_and_b_13 | a_xor_b_13 & cin_13; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_13 = {cout_13,sum_13}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_14 = io_in_0[14]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_14 = io_in_1[14]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_14 = io_in_2[14]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_14 = a_14 ^ b_14; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_14 = a_14 & b_14; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_14 = a_xor_b_14 ^ cin_14; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_14 = a_and_b_14 | a_xor_b_14 & cin_14; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_14 = {cout_14,sum_14}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_15 = io_in_0[15]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_15 = io_in_1[15]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_15 = io_in_2[15]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_15 = a_15 ^ b_15; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_15 = a_15 & b_15; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_15 = a_xor_b_15 ^ cin_15; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_15 = a_and_b_15 | a_xor_b_15 & cin_15; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_15 = {cout_15,sum_15}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_16 = io_in_0[16]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_16 = io_in_1[16]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_16 = io_in_2[16]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_16 = a_16 ^ b_16; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_16 = a_16 & b_16; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_16 = a_xor_b_16 ^ cin_16; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_16 = a_and_b_16 | a_xor_b_16 & cin_16; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_16 = {cout_16,sum_16}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_17 = io_in_0[17]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_17 = io_in_1[17]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_17 = io_in_2[17]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_17 = a_17 ^ b_17; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_17 = a_17 & b_17; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_17 = a_xor_b_17 ^ cin_17; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_17 = a_and_b_17 | a_xor_b_17 & cin_17; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_17 = {cout_17,sum_17}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_18 = io_in_0[18]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_18 = io_in_1[18]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_18 = io_in_2[18]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_18 = a_18 ^ b_18; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_18 = a_18 & b_18; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_18 = a_xor_b_18 ^ cin_18; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_18 = a_and_b_18 | a_xor_b_18 & cin_18; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_18 = {cout_18,sum_18}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_19 = io_in_0[19]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_19 = io_in_1[19]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_19 = io_in_2[19]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_19 = a_19 ^ b_19; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_19 = a_19 & b_19; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_19 = a_xor_b_19 ^ cin_19; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_19 = a_and_b_19 | a_xor_b_19 & cin_19; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_19 = {cout_19,sum_19}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_20 = io_in_0[20]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_20 = io_in_1[20]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_20 = io_in_2[20]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_20 = a_20 ^ b_20; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_20 = a_20 & b_20; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_20 = a_xor_b_20 ^ cin_20; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_20 = a_and_b_20 | a_xor_b_20 & cin_20; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_20 = {cout_20,sum_20}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_21 = io_in_0[21]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_21 = io_in_1[21]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_21 = io_in_2[21]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_21 = a_21 ^ b_21; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_21 = a_21 & b_21; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_21 = a_xor_b_21 ^ cin_21; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_21 = a_and_b_21 | a_xor_b_21 & cin_21; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_21 = {cout_21,sum_21}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_22 = io_in_0[22]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_22 = io_in_1[22]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_22 = io_in_2[22]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_22 = a_22 ^ b_22; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_22 = a_22 & b_22; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_22 = a_xor_b_22 ^ cin_22; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_22 = a_and_b_22 | a_xor_b_22 & cin_22; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_22 = {cout_22,sum_22}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_23 = io_in_0[23]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_23 = io_in_1[23]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_23 = io_in_2[23]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_23 = a_23 ^ b_23; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_23 = a_23 & b_23; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_23 = a_xor_b_23 ^ cin_23; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_23 = a_and_b_23 | a_xor_b_23 & cin_23; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_23 = {cout_23,sum_23}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_24 = io_in_0[24]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_24 = io_in_1[24]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_24 = io_in_2[24]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_24 = a_24 ^ b_24; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_24 = a_24 & b_24; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_24 = a_xor_b_24 ^ cin_24; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_24 = a_and_b_24 | a_xor_b_24 & cin_24; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_24 = {cout_24,sum_24}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_25 = io_in_0[25]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_25 = io_in_1[25]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_25 = io_in_2[25]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_25 = a_25 ^ b_25; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_25 = a_25 & b_25; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_25 = a_xor_b_25 ^ cin_25; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_25 = a_and_b_25 | a_xor_b_25 & cin_25; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_25 = {cout_25,sum_25}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire  a_26 = io_in_0[26]; // @[src/main/scala/fudian/FDIV.scala 678:32]
  wire  b_26 = io_in_1[26]; // @[src/main/scala/fudian/FDIV.scala 678:45]
  wire  cin_26 = io_in_2[26]; // @[src/main/scala/fudian/FDIV.scala 678:58]
  wire  a_xor_b_26 = a_26 ^ b_26; // @[src/main/scala/fudian/FDIV.scala 679:21]
  wire  a_and_b_26 = a_26 & b_26; // @[src/main/scala/fudian/FDIV.scala 680:21]
  wire  sum_26 = a_xor_b_26 ^ cin_26; // @[src/main/scala/fudian/FDIV.scala 681:23]
  wire  cout_26 = a_and_b_26 | a_xor_b_26 & cin_26; // @[src/main/scala/fudian/FDIV.scala 682:24]
  wire [1:0] temp_26 = {cout_26,sum_26}; // @[src/main/scala/fudian/FDIV.scala 683:13]
  wire [5:0] io_out_0_lo_lo = {temp_5[0],temp_4[0],temp_3[0],temp_2[0],temp_1[0],temp_0[0]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [12:0] io_out_0_lo = {temp_12[0],temp_11[0],temp_10[0],temp_9[0],temp_8[0],temp_7[0],temp_6[0],io_out_0_lo_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [6:0] io_out_0_hi_lo = {temp_19[0],temp_18[0],temp_17[0],temp_16[0],temp_15[0],temp_14[0],temp_13[0]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [13:0] io_out_0_hi = {temp_26[0],temp_25[0],temp_24[0],temp_23[0],temp_22[0],temp_21[0],temp_20[0],io_out_0_hi_lo
    }; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [5:0] io_out_1_lo_lo = {temp_5[1],temp_4[1],temp_3[1],temp_2[1],temp_1[1],temp_0[1]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [12:0] io_out_1_lo = {temp_12[1],temp_11[1],temp_10[1],temp_9[1],temp_8[1],temp_7[1],temp_6[1],io_out_1_lo_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [6:0] io_out_1_hi_lo = {temp_19[1],temp_18[1],temp_17[1],temp_16[1],temp_15[1],temp_14[1],temp_13[1]}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  wire [13:0] io_out_1_hi = {temp_26[1],temp_25[1],temp_24[1],temp_23[1],temp_22[1],temp_21[1],temp_20[1],io_out_1_hi_lo
    }; // @[src/main/scala/fudian/FDIV.scala 685:54]
  assign io_out_0 = {io_out_0_hi,io_out_0_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
  assign io_out_1 = {io_out_1_hi,io_out_1_lo}; // @[src/main/scala/fudian/FDIV.scala 685:54]
endmodule
module SqrtIterModule(
  input         clock,
  input  [24:0] io_a, // @[src/main/scala/fudian/FDIV.scala 513:14]
  input  [1:0]  io_state, // @[src/main/scala/fudian/FDIV.scala 513:14]
  output [26:0] io_rem, // @[src/main/scala/fudian/FDIV.scala 513:14]
  output [25:0] io_res, // @[src/main/scala/fudian/FDIV.scala 513:14]
  output [25:0] io_resM1 // @[src/main/scala/fudian/FDIV.scala 513:14]
);
`ifdef RANDOMIZE_REG_INIT
  reg [31:0] _RAND_0;
  reg [31:0] _RAND_1;
  reg [31:0] _RAND_2;
  reg [31:0] _RAND_3;
  reg [31:0] _RAND_4;
  reg [31:0] _RAND_5;
`endif // RANDOMIZE_REG_INIT
  wire [7:0] signs_csa_sel_0_io_in_0; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_0_io_in_1; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_0_io_in_2; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_0_io_out_0; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_0_io_out_1; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_1_io_in_0; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_1_io_in_1; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_1_io_in_2; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_1_io_out_0; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_1_io_out_1; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_2_io_in_0; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_2_io_in_1; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_2_io_in_2; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_2_io_out_0; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_2_io_out_1; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_3_io_in_0; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_3_io_in_1; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_3_io_in_2; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_3_io_out_0; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [7:0] signs_csa_sel_3_io_out_1; // @[src/main/scala/fudian/FDIV.scala 571:21]
  wire [26:0] csa_iter_io_in_0; // @[src/main/scala/fudian/FDIV.scala 601:23]
  wire [26:0] csa_iter_io_in_1; // @[src/main/scala/fudian/FDIV.scala 601:23]
  wire [26:0] csa_iter_io_in_2; // @[src/main/scala/fudian/FDIV.scala 601:23]
  wire [26:0] csa_iter_io_out_0; // @[src/main/scala/fudian/FDIV.scala 601:23]
  wire [26:0] csa_iter_io_out_1; // @[src/main/scala/fudian/FDIV.scala 601:23]
  wire [26:0] wsInit = {2'h3,io_a}; // @[src/main/scala/fudian/FDIV.scala 527:19]
  wire [7:0] _signs_T_16 = {signs_csa_sel_3_io_out_1[6:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 590:43]
  wire [7:0] _signs_T_18 = signs_csa_sel_3_io_out_0 + _signs_T_16; // @[src/main/scala/fudian/FDIV.scala 590:20]
  wire  signs_3 = _signs_T_18[7]; // @[src/main/scala/fudian/FDIV.scala 590:49]
  wire [7:0] _signs_T_11 = {signs_csa_sel_2_io_out_1[6:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 590:43]
  wire [7:0] _signs_T_13 = signs_csa_sel_2_io_out_0 + _signs_T_11; // @[src/main/scala/fudian/FDIV.scala 590:20]
  wire  signs_2 = _signs_T_13[7]; // @[src/main/scala/fudian/FDIV.scala 590:49]
  wire [7:0] _signs_T_6 = {signs_csa_sel_1_io_out_1[6:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 590:43]
  wire [7:0] _signs_T_8 = signs_csa_sel_1_io_out_0 + _signs_T_6; // @[src/main/scala/fudian/FDIV.scala 590:20]
  wire  signs_1 = _signs_T_8[7]; // @[src/main/scala/fudian/FDIV.scala 590:49]
  wire [7:0] _signs_T_1 = {signs_csa_sel_0_io_out_1[6:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 590:43]
  wire [7:0] _signs_T_3 = signs_csa_sel_0_io_out_0 + _signs_T_1; // @[src/main/scala/fudian/FDIV.scala 590:20]
  wire  signs_0 = _signs_T_3[7]; // @[src/main/scala/fudian/FDIV.scala 590:49]
  wire [3:0] _s_T = {signs_3,signs_2,signs_1,signs_0}; // @[src/main/scala/fudian/FDIV.scala 592:25]
  wire  _s_sel_q_4_T_3 = ~_s_T[2]; // @[src/main/scala/fudian/FDIV.scala 643:32]
  wire  _s_sel_q_4_T_6 = ~_s_T[1]; // @[src/main/scala/fudian/FDIV.scala 643:47]
  wire  s_sel_q_4 = ~_s_T[3] & ~_s_T[2] & ~_s_T[1]; // @[src/main/scala/fudian/FDIV.scala 643:44]
  wire  s_sel_q_3 = _s_T[3] & _s_sel_q_4_T_3 & _s_sel_q_4_T_6; // @[src/main/scala/fudian/FDIV.scala 642:42]
  wire  s_sel_q_2 = _s_T[2] & _s_sel_q_4_T_6; // @[src/main/scala/fudian/FDIV.scala 641:27]
  wire  s_sel_q_1 = ~_s_T[0] & _s_T[1] & _s_T[2]; // @[src/main/scala/fudian/FDIV.scala 640:42]
  wire  s_sel_q_0 = _s_T[0] & _s_T[1] & _s_T[2]; // @[src/main/scala/fudian/FDIV.scala 639:40]
  wire [4:0] s = {s_sel_q_4,s_sel_q_3,s_sel_q_2,s_sel_q_1,s_sel_q_0}; // @[src/main/scala/fudian/FDIV.scala 644:10]
  reg [25:0] aReg; // @[src/main/scala/fudian/FDIV.scala 538:23]
  wire [27:0] _aIter_quotNext_T_1 = {aReg, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 651:21]
  wire [27:0] _aIter_quotNext_T_2 = _aIter_quotNext_T_1 | 28'h2; // @[src/main/scala/fudian/FDIV.scala 651:26]
  wire [27:0] _aIter_quotNext_T_15 = s[4] ? _aIter_quotNext_T_2 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _aIter_quotNext_T_5 = _aIter_quotNext_T_1 | 28'h1; // @[src/main/scala/fudian/FDIV.scala 652:26]
  wire [27:0] _aIter_quotNext_T_16 = s[3] ? _aIter_quotNext_T_5 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _aIter_quotNext_T_20 = _aIter_quotNext_T_15 | _aIter_quotNext_T_16; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _aIter_quotNext_T_17 = s[2] ? _aIter_quotNext_T_1 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _aIter_quotNext_T_21 = _aIter_quotNext_T_20 | _aIter_quotNext_T_17; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  reg [25:0] bReg; // @[src/main/scala/fudian/FDIV.scala 539:23]
  wire [27:0] _aIter_quotNext_T_10 = {bReg, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 654:23]
  wire [27:0] _aIter_quotNext_T_11 = _aIter_quotNext_T_10 | 28'h3; // @[src/main/scala/fudian/FDIV.scala 654:28]
  wire [27:0] _aIter_quotNext_T_18 = s[1] ? _aIter_quotNext_T_11 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _aIter_quotNext_T_22 = _aIter_quotNext_T_21 | _aIter_quotNext_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _aIter_quotNext_T_14 = _aIter_quotNext_T_10 | 28'h2; // @[src/main/scala/fudian/FDIV.scala 655:28]
  wire [27:0] _aIter_quotNext_T_19 = s[0] ? _aIter_quotNext_T_14 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] aIter_quotNext = _aIter_quotNext_T_22 | _aIter_quotNext_T_19; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [25:0] aIter = aIter_quotNext[25:0]; // @[src/main/scala/fudian/FDIV.scala 664:14]
  wire  _aReg_T_4 = io_state[0] | io_state[1]; // @[src/main/scala/fudian/FDIV.scala 538:74]
  wire [27:0] _bIter_quotM1Next_T_15 = s[4] ? _aIter_quotNext_T_5 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _bIter_quotM1Next_T_16 = s[3] ? _aIter_quotNext_T_1 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _bIter_quotM1Next_T_20 = _bIter_quotM1Next_T_15 | _bIter_quotM1Next_T_16; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _bIter_quotM1Next_T_17 = s[2] ? _aIter_quotNext_T_11 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _bIter_quotM1Next_T_21 = _bIter_quotM1Next_T_20 | _bIter_quotM1Next_T_17; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _bIter_quotM1Next_T_18 = s[1] ? _aIter_quotNext_T_14 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _bIter_quotM1Next_T_22 = _bIter_quotM1Next_T_21 | _bIter_quotM1Next_T_18; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] _bIter_quotM1Next_T_14 = _aIter_quotNext_T_10 | 28'h1; // @[src/main/scala/fudian/FDIV.scala 662:28]
  wire [27:0] _bIter_quotM1Next_T_19 = s[0] ? _bIter_quotM1Next_T_14 : 28'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [27:0] bIter_quotM1Next = _bIter_quotM1Next_T_22 | _bIter_quotM1Next_T_19; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [25:0] bIter = bIter_quotM1Next[25:0]; // @[src/main/scala/fudian/FDIV.scala 664:38]
  reg [2:0] aHeadReg; // @[src/main/scala/fudian/FDIV.scala 540:21]
  wire [26:0] wsIter = csa_iter_io_out_0; // @[src/main/scala/fudian/FDIV.scala 605:30]
  reg [26:0] wsReg; // @[src/main/scala/fudian/FDIV.scala 542:24]
  wire [26:0] wcIter = {csa_iter_io_out_1[25:0], 1'h0}; // @[src/main/scala/fudian/FDIV.scala 606:41]
  reg [26:0] wcReg; // @[src/main/scala/fudian/FDIV.scala 543:24]
  reg [31:0] jReg; // @[src/main/scala/fudian/FDIV.scala 545:23]
  wire [31:0] _jReg_T_2 = jReg + 32'h1; // @[src/main/scala/fudian/FDIV.scala 545:50]
  wire  _lookup_T = jReg == 32'h1; // @[src/main/scala/fudian/FDIV.scala 548:22]
  wire [2:0] lookup = jReg == 32'h1 ? 3'h5 : aHeadReg; // @[src/main/scala/fudian/FDIV.scala 548:19]
  wire [5:0] _mNeg_T_2 = 3'h1 == lookup ? 6'he : 6'hd; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_4 = 3'h2 == lookup ? 6'h10 : _mNeg_T_2; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_6 = 3'h3 == lookup ? 6'h11 : _mNeg_T_4; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_8 = 3'h4 == lookup ? 6'h12 : _mNeg_T_6; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_10 = 3'h5 == lookup ? 6'h14 : _mNeg_T_8; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_12 = 3'h6 == lookup ? 6'h16 : _mNeg_T_10; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_14 = 3'h7 == lookup ? 6'h17 : _mNeg_T_12; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire  mNeg_signBit = _mNeg_T_14[5]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [6:0] _mNeg_T_15 = {mNeg_signBit,_mNeg_T_14}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [5:0] _mNeg_T_19 = 3'h1 == lookup ? 6'h5 : 6'h4; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_21 = 3'h2 == lookup ? 6'h6 : _mNeg_T_19; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_23 = 3'h3 == lookup ? 6'h6 : _mNeg_T_21; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_25 = 3'h4 == lookup ? 6'h6 : _mNeg_T_23; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_27 = 3'h5 == lookup ? 6'h8 : _mNeg_T_25; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_29 = 3'h6 == lookup ? 6'h8 : _mNeg_T_27; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_31 = 3'h7 == lookup ? 6'h8 : _mNeg_T_29; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire  mNeg_signBit_1 = _mNeg_T_31[5]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [6:0] _mNeg_T_32 = {mNeg_signBit_1,_mNeg_T_31}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [5:0] _mNeg_T_42 = 3'h4 == lookup ? 6'h3a : 6'h3c; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_44 = 3'h5 == lookup ? 6'h3a : _mNeg_T_42; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_46 = 3'h6 == lookup ? 6'h38 : _mNeg_T_44; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_48 = 3'h7 == lookup ? 6'h38 : _mNeg_T_46; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire  mNeg_signBit_2 = _mNeg_T_48[5]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [6:0] _mNeg_T_49 = {mNeg_signBit_2,_mNeg_T_48}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [5:0] _mNeg_T_53 = 3'h1 == lookup ? 6'h32 : 6'h34; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_55 = 3'h2 == lookup ? 6'h30 : _mNeg_T_53; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_57 = 3'h3 == lookup ? 6'h30 : _mNeg_T_55; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_59 = 3'h4 == lookup ? 6'h2e : _mNeg_T_57; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_61 = 3'h5 == lookup ? 6'h2c : _mNeg_T_59; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_63 = 3'h6 == lookup ? 6'h2c : _mNeg_T_61; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire [5:0] _mNeg_T_65 = 3'h7 == lookup ? 6'h2a : _mNeg_T_63; // @[src/main/scala/fudian/FDIV.scala 551:44]
  wire  mNeg_signBit_3 = _mNeg_T_65[5]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [6:0] _mNeg_T_66 = {mNeg_signBit_3,_mNeg_T_65}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [29:0] _f_T = {bReg, 4'h0}; // @[src/main/scala/fudian/FDIV.scala 594:11]
  wire [29:0] _f_T_1 = _f_T | 30'hc; // @[src/main/scala/fudian/FDIV.scala 594:16]
  wire [28:0] _f_T_2 = {bReg, 3'h0}; // @[src/main/scala/fudian/FDIV.scala 595:11]
  wire [28:0] _f_T_3 = _f_T_2 | 29'h7; // @[src/main/scala/fudian/FDIV.scala 595:16]
  wire [25:0] _f_T_4 = ~aReg; // @[src/main/scala/fudian/FDIV.scala 597:6]
  wire [28:0] _f_T_5 = {_f_T_4, 3'h0}; // @[src/main/scala/fudian/FDIV.scala 597:12]
  wire [28:0] _f_T_6 = _f_T_5 | 29'h7; // @[src/main/scala/fudian/FDIV.scala 597:17]
  wire [29:0] _f_T_8 = {_f_T_4, 4'h0}; // @[src/main/scala/fudian/FDIV.scala 598:12]
  wire [29:0] _f_T_9 = _f_T_8 | 30'hc; // @[src/main/scala/fudian/FDIV.scala 598:17]
  wire [29:0] _f_T_15 = s[0] ? _f_T_1 : 30'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [28:0] _f_T_16 = s[1] ? _f_T_3 : 29'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [28:0] _f_T_18 = s[3] ? _f_T_6 : 29'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [29:0] _f_T_19 = s[4] ? _f_T_9 : 30'h0; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [29:0] _GEN_5 = {{1'd0}, _f_T_16}; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [29:0] _f_T_20 = _f_T_15 | _GEN_5; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [29:0] _GEN_6 = {{1'd0}, _f_T_18}; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [29:0] _f_T_22 = _f_T_20 | _GEN_6; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [29:0] _f_T_23 = _f_T_22 | _f_T_19; // @[src/main/scala/chisel3/util/Mux.scala 30:73]
  wire [28:0] _csa_iter_io_in_0_T = {wsReg, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 602:29]
  wire [28:0] _csa_iter_io_in_1_T = {wcReg, 2'h0}; // @[src/main/scala/fudian/FDIV.scala 603:29]
  wire [28:0] f = _f_T_23[28:0]; // @[src/main/scala/fudian/FDIV.scala 535:15 593:5]
  wire [53:0] _GEN_7 = {f, 25'h0}; // @[src/main/scala/fudian/FDIV.scala 604:26]
  wire [59:0] _csa_iter_io_in_2_T = {{6'd0}, _GEN_7}; // @[src/main/scala/fudian/FDIV.scala 604:26]
  wire [32:0] _csa_iter_io_in_2_T_1 = {jReg, 1'h0}; // @[src/main/scala/fudian/FDIV.scala 604:46]
  wire [59:0] _csa_iter_io_in_2_T_2 = _csa_iter_io_in_2_T >> _csa_iter_io_in_2_T_1; // @[src/main/scala/fudian/FDIV.scala 604:40]
  wire [25:0] _aHeadReg_T_1 = aIter >> _csa_iter_io_in_2_T_1; // @[src/main/scala/fudian/FDIV.scala 625:24]
  wire [2:0] _aHeadReg_T_5 = {aIter[0],2'h0}; // @[src/main/scala/fudian/FDIV.scala 628:10]
  wire [31:0] _aHeadReg_T_7 = jReg - 32'h2; // @[src/main/scala/fudian/FDIV.scala 629:20]
  wire [32:0] _aHeadReg_T_8 = {_aHeadReg_T_7, 1'h0}; // @[src/main/scala/fudian/FDIV.scala 629:27]
  wire [25:0] _aHeadReg_T_9 = aIter >> _aHeadReg_T_8; // @[src/main/scala/fudian/FDIV.scala 629:13]
  wire [25:0] _aHeadReg_T_10 = _lookup_T ? {{23'd0}, _aHeadReg_T_5} : _aHeadReg_T_9; // @[src/main/scala/fudian/FDIV.scala 627:8]
  wire [25:0] _aHeadReg_T_11 = _aHeadReg_T_1[0] ? 26'h7 : _aHeadReg_T_10; // @[src/main/scala/fudian/FDIV.scala 625:18]
  CSA3_2_31 signs_csa_sel_0 ( // @[src/main/scala/fudian/FDIV.scala 571:21]
    .io_in_0(signs_csa_sel_0_io_in_0),
    .io_in_1(signs_csa_sel_0_io_in_1),
    .io_in_2(signs_csa_sel_0_io_in_2),
    .io_out_0(signs_csa_sel_0_io_out_0),
    .io_out_1(signs_csa_sel_0_io_out_1)
  );
  CSA3_2_31 signs_csa_sel_1 ( // @[src/main/scala/fudian/FDIV.scala 571:21]
    .io_in_0(signs_csa_sel_1_io_in_0),
    .io_in_1(signs_csa_sel_1_io_in_1),
    .io_in_2(signs_csa_sel_1_io_in_2),
    .io_out_0(signs_csa_sel_1_io_out_0),
    .io_out_1(signs_csa_sel_1_io_out_1)
  );
  CSA3_2_31 signs_csa_sel_2 ( // @[src/main/scala/fudian/FDIV.scala 571:21]
    .io_in_0(signs_csa_sel_2_io_in_0),
    .io_in_1(signs_csa_sel_2_io_in_1),
    .io_in_2(signs_csa_sel_2_io_in_2),
    .io_out_0(signs_csa_sel_2_io_out_0),
    .io_out_1(signs_csa_sel_2_io_out_1)
  );
  CSA3_2_31 signs_csa_sel_3 ( // @[src/main/scala/fudian/FDIV.scala 571:21]
    .io_in_0(signs_csa_sel_3_io_in_0),
    .io_in_1(signs_csa_sel_3_io_in_1),
    .io_in_2(signs_csa_sel_3_io_in_2),
    .io_out_0(signs_csa_sel_3_io_out_0),
    .io_out_1(signs_csa_sel_3_io_out_1)
  );
  CSA3_2_35 csa_iter ( // @[src/main/scala/fudian/FDIV.scala 601:23]
    .io_in_0(csa_iter_io_in_0),
    .io_in_1(csa_iter_io_in_1),
    .io_in_2(csa_iter_io_in_2),
    .io_out_0(csa_iter_io_out_0),
    .io_out_1(csa_iter_io_out_1)
  );
  assign io_rem = wsReg + wcReg; // @[src/main/scala/fudian/FDIV.scala 631:19]
  assign io_res = aReg; // @[src/main/scala/fudian/FDIV.scala 632:10]
  assign io_resM1 = bReg; // @[src/main/scala/fudian/FDIV.scala 633:12]
  assign signs_csa_sel_0_io_in_0 = wsReg[26:19]; // @[src/main/scala/fudian/FDIV.scala 572:31]
  assign signs_csa_sel_0_io_in_1 = wcReg[26:19]; // @[src/main/scala/fudian/FDIV.scala 573:31]
  assign signs_csa_sel_0_io_in_2 = {_mNeg_T_15,1'h0}; // @[src/main/scala/fudian/FDIV.scala 551:8]
  assign signs_csa_sel_1_io_in_0 = wsReg[26:19]; // @[src/main/scala/fudian/FDIV.scala 572:31]
  assign signs_csa_sel_1_io_in_1 = wcReg[26:19]; // @[src/main/scala/fudian/FDIV.scala 573:31]
  assign signs_csa_sel_1_io_in_2 = {_mNeg_T_32,1'h0}; // @[src/main/scala/fudian/FDIV.scala 551:8]
  assign signs_csa_sel_2_io_in_0 = wsReg[26:19]; // @[src/main/scala/fudian/FDIV.scala 572:31]
  assign signs_csa_sel_2_io_in_1 = wcReg[26:19]; // @[src/main/scala/fudian/FDIV.scala 573:31]
  assign signs_csa_sel_2_io_in_2 = {_mNeg_T_49,1'h0}; // @[src/main/scala/fudian/FDIV.scala 551:8]
  assign signs_csa_sel_3_io_in_0 = wsReg[26:19]; // @[src/main/scala/fudian/FDIV.scala 572:31]
  assign signs_csa_sel_3_io_in_1 = wcReg[26:19]; // @[src/main/scala/fudian/FDIV.scala 573:31]
  assign signs_csa_sel_3_io_in_2 = {_mNeg_T_66,1'h0}; // @[src/main/scala/fudian/FDIV.scala 551:8]
  assign csa_iter_io_in_0 = _csa_iter_io_in_0_T[26:0]; // @[src/main/scala/fudian/FDIV.scala 602:20]
  assign csa_iter_io_in_1 = _csa_iter_io_in_1_T[26:0]; // @[src/main/scala/fudian/FDIV.scala 603:20]
  assign csa_iter_io_in_2 = _csa_iter_io_in_2_T_2[26:0]; // @[src/main/scala/fudian/FDIV.scala 604:20]
  always @(posedge clock) begin
    if (io_state[0] | io_state[1]) begin // @[src/main/scala/fudian/FDIV.scala 538:23]
      if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 538:27]
        aReg <= 26'h1;
      end else begin
        aReg <= aIter;
      end
    end
    if (_aReg_T_4) begin // @[src/main/scala/fudian/FDIV.scala 539:23]
      if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 539:27]
        bReg <= 26'h0;
      end else begin
        bReg <= bIter;
      end
    end
    aHeadReg <= _aHeadReg_T_11[2:0]; // @[src/main/scala/fudian/FDIV.scala 625:12]
    if (_aReg_T_4) begin // @[src/main/scala/fudian/FDIV.scala 542:24]
      if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 542:28]
        wsReg <= wsInit;
      end else begin
        wsReg <= wsIter;
      end
    end
    if (_aReg_T_4) begin // @[src/main/scala/fudian/FDIV.scala 543:24]
      if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 543:28]
        wcReg <= 27'h0;
      end else begin
        wcReg <= wcIter;
      end
    end
    if (_aReg_T_4) begin // @[src/main/scala/fudian/FDIV.scala 545:23]
      if (io_state[0]) begin // @[src/main/scala/fudian/FDIV.scala 545:27]
        jReg <= 32'h1;
      end else begin
        jReg <= _jReg_T_2;
      end
    end
  end
// Register and memory initialization
`ifdef RANDOMIZE_GARBAGE_ASSIGN
`define RANDOMIZE
`endif
`ifdef RANDOMIZE_INVALID_ASSIGN
`define RANDOMIZE
`endif
`ifdef RANDOMIZE_REG_INIT
`define RANDOMIZE
`endif
`ifdef RANDOMIZE_MEM_INIT
`define RANDOMIZE
`endif
`ifndef RANDOM
`define RANDOM $random
`endif
`ifdef RANDOMIZE_MEM_INIT
  integer initvar;
`endif
`ifndef SYNTHESIS
`ifdef FIRRTL_BEFORE_INITIAL
`FIRRTL_BEFORE_INITIAL
`endif
initial begin
  `ifdef RANDOMIZE
    `ifdef INIT_RANDOM
      `INIT_RANDOM
    `endif
    `ifndef VERILATOR
      `ifdef RANDOMIZE_DELAY
        #`RANDOMIZE_DELAY begin end
      `else
        #0.002 begin end
      `endif
    `endif
`ifdef RANDOMIZE_REG_INIT
  _RAND_0 = {1{`RANDOM}};
  aReg = _RAND_0[25:0];
  _RAND_1 = {1{`RANDOM}};
  bReg = _RAND_1[25:0];
  _RAND_2 = {1{`RANDOM}};
  aHeadReg = _RAND_2[2:0];
  _RAND_3 = {1{`RANDOM}};
  wsReg = _RAND_3[26:0];
  _RAND_4 = {1{`RANDOM}};
  wcReg = _RAND_4[26:0];
  _RAND_5 = {1{`RANDOM}};
  jReg = _RAND_5[31:0];
`endif // RANDOMIZE_REG_INIT
  `endif // RANDOMIZE
end // initial
`ifdef FIRRTL_AFTER_INITIAL
`FIRRTL_AFTER_INITIAL
`endif
`endif // SYNTHESIS
endmodule
module RoundingUnit(
  input  [22:0] io_in, // @[src/main/scala/fudian/RoundingUnit.scala 7:14]
  input         io_roundIn, // @[src/main/scala/fudian/RoundingUnit.scala 7:14]
  input         io_stickyIn, // @[src/main/scala/fudian/RoundingUnit.scala 7:14]
  input         io_signIn, // @[src/main/scala/fudian/RoundingUnit.scala 7:14]
  input  [2:0]  io_rm, // @[src/main/scala/fudian/RoundingUnit.scala 7:14]
  output [22:0] io_out, // @[src/main/scala/fudian/RoundingUnit.scala 7:14]
  output        io_inexact, // @[src/main/scala/fudian/RoundingUnit.scala 7:14]
  output        io_cout // @[src/main/scala/fudian/RoundingUnit.scala 7:14]
);
  wire  g = io_in[0]; // @[src/main/scala/fudian/RoundingUnit.scala 19:25]
  wire  inexact = io_roundIn | io_stickyIn; // @[src/main/scala/fudian/RoundingUnit.scala 20:19]
  wire  _r_up_T_4 = io_roundIn & io_stickyIn | io_roundIn & ~io_stickyIn & g; // @[src/main/scala/fudian/RoundingUnit.scala 25:24]
  wire  _r_up_T_6 = inexact & ~io_signIn; // @[src/main/scala/fudian/RoundingUnit.scala 27:23]
  wire  _r_up_T_7 = inexact & io_signIn; // @[src/main/scala/fudian/RoundingUnit.scala 28:23]
  wire  _r_up_T_11 = 3'h1 == io_rm ? 1'h0 : 3'h0 == io_rm & _r_up_T_4; // @[src/main/scala/fudian/RoundingUnit.scala 23:13]
  wire  _r_up_T_13 = 3'h3 == io_rm ? _r_up_T_6 : _r_up_T_11; // @[src/main/scala/fudian/RoundingUnit.scala 23:13]
  wire  _r_up_T_15 = 3'h2 == io_rm ? _r_up_T_7 : _r_up_T_13; // @[src/main/scala/fudian/RoundingUnit.scala 23:13]
  wire  r_up = 3'h4 == io_rm ? io_roundIn : _r_up_T_15; // @[src/main/scala/fudian/RoundingUnit.scala 23:13]
  wire [22:0] out_r_up = io_in + 23'h1; // @[src/main/scala/fudian/RoundingUnit.scala 32:24]
  assign io_out = r_up ? out_r_up : io_in; // @[src/main/scala/fudian/RoundingUnit.scala 33:16]
  assign io_inexact = io_roundIn | io_stickyIn; // @[src/main/scala/fudian/RoundingUnit.scala 20:19]
  assign io_cout = r_up & &io_in; // @[src/main/scala/fudian/RoundingUnit.scala 36:19]
endmodule
module FDIV(
  input         clock,
  input         reset,
  input  [31:0] io_a, // @[src/main/scala/fudian/FDIV.scala 144:14]
  input  [31:0] io_b, // @[src/main/scala/fudian/FDIV.scala 144:14]
  input  [2:0]  io_rm, // @[src/main/scala/fudian/FDIV.scala 144:14]
  output [31:0] io_result, // @[src/main/scala/fudian/FDIV.scala 144:14]
  output [4:0]  io_fflags, // @[src/main/scala/fudian/FDIV.scala 144:14]
  input         io_specialIO_in_valid, // @[src/main/scala/fudian/FDIV.scala 144:14]
  input         io_specialIO_out_ready, // @[src/main/scala/fudian/FDIV.scala 144:14]
  output        io_specialIO_in_ready, // @[src/main/scala/fudian/FDIV.scala 144:14]
  output        io_specialIO_out_valid, // @[src/main/scala/fudian/FDIV.scala 144:14]
  input         io_specialIO_isSqrt, // @[src/main/scala/fudian/FDIV.scala 144:14]
  input         io_specialIO_kill // @[src/main/scala/fudian/FDIV.scala 144:14]
);
`ifdef RANDOMIZE_REG_INIT
  reg [31:0] _RAND_0;
  reg [31:0] _RAND_1;
  reg [31:0] _RAND_2;
  reg [31:0] _RAND_3;
  reg [31:0] _RAND_4;
  reg [31:0] _RAND_5;
  reg [31:0] _RAND_6;
  reg [31:0] _RAND_7;
  reg [31:0] _RAND_8;
  reg [31:0] _RAND_9;
  reg [31:0] _RAND_10;
  reg [31:0] _RAND_11;
  reg [31:0] _RAND_12;
  reg [31:0] _RAND_13;
  reg [31:0] _RAND_14;
  reg [31:0] _RAND_15;
  reg [31:0] _RAND_16;
  reg [31:0] _RAND_17;
  reg [31:0] _RAND_18;
  reg [31:0] _RAND_19;
  reg [31:0] _RAND_20;
  reg [31:0] _RAND_21;
  reg [31:0] _RAND_22;
  reg [31:0] _RAND_23;
  reg [31:0] _RAND_24;
  reg [31:0] _RAND_25;
  reg [31:0] _RAND_26;
  reg [31:0] _RAND_27;
  reg [31:0] _RAND_28;
`endif // RANDOMIZE_REG_INIT
  wire [23:0] aLZC_clz_io_in; // @[src/main/scala/fudian/utils/CLZ.scala 22:21]
  wire [4:0] aLZC_clz_io_out; // @[src/main/scala/fudian/utils/CLZ.scala 22:21]
  wire [23:0] dLZC_clz_io_in; // @[src/main/scala/fudian/utils/CLZ.scala 22:21]
  wire [4:0] dLZC_clz_io_out; // @[src/main/scala/fudian/utils/CLZ.scala 22:21]
  wire  divModule_clock; // @[src/main/scala/fudian/FDIV.scala 301:25]
  wire [23:0] divModule_io_a; // @[src/main/scala/fudian/FDIV.scala 301:25]
  wire [23:0] divModule_io_d; // @[src/main/scala/fudian/FDIV.scala 301:25]
  wire [1:0] divModule_io_state; // @[src/main/scala/fudian/FDIV.scala 301:25]
  wire  divModule_io_lastIterDoHalf; // @[src/main/scala/fudian/FDIV.scala 301:25]
  wire  divModule_io_sigCmp; // @[src/main/scala/fudian/FDIV.scala 301:25]
  wire [27:0] divModule_io_rem; // @[src/main/scala/fudian/FDIV.scala 301:25]
  wire [25:0] divModule_io_quot; // @[src/main/scala/fudian/FDIV.scala 301:25]
  wire [25:0] divModule_io_quotM1; // @[src/main/scala/fudian/FDIV.scala 301:25]
  wire  sqrtModule_clock; // @[src/main/scala/fudian/FDIV.scala 308:26]
  wire [24:0] sqrtModule_io_a; // @[src/main/scala/fudian/FDIV.scala 308:26]
  wire [1:0] sqrtModule_io_state; // @[src/main/scala/fudian/FDIV.scala 308:26]
  wire [26:0] sqrtModule_io_rem; // @[src/main/scala/fudian/FDIV.scala 308:26]
  wire [25:0] sqrtModule_io_res; // @[src/main/scala/fudian/FDIV.scala 308:26]
  wire [25:0] sqrtModule_io_resM1; // @[src/main/scala/fudian/FDIV.scala 308:26]
  wire [22:0] rounder_io_in; // @[src/main/scala/fudian/FDIV.scala 321:23]
  wire  rounder_io_roundIn; // @[src/main/scala/fudian/FDIV.scala 321:23]
  wire  rounder_io_stickyIn; // @[src/main/scala/fudian/FDIV.scala 321:23]
  wire  rounder_io_signIn; // @[src/main/scala/fudian/FDIV.scala 321:23]
  wire [2:0] rounder_io_rm; // @[src/main/scala/fudian/FDIV.scala 321:23]
  wire [22:0] rounder_io_out; // @[src/main/scala/fudian/FDIV.scala 321:23]
  wire  rounder_io_inexact; // @[src/main/scala/fudian/FDIV.scala 321:23]
  wire  rounder_io_cout; // @[src/main/scala/fudian/FDIV.scala 321:23]
  wire  fp_a_sign = io_a[31]; // @[src/main/scala/fudian/package.scala 59:19]
  wire [7:0] fp_a_exp = io_a[30:23]; // @[src/main/scala/fudian/package.scala 60:18]
  wire [22:0] fp_a_sig = io_a[22:0]; // @[src/main/scala/fudian/package.scala 61:18]
  wire  fp_b_sign = io_b[31]; // @[src/main/scala/fudian/package.scala 59:19]
  wire [7:0] fp_b_exp = io_b[30:23]; // @[src/main/scala/fudian/package.scala 60:18]
  wire [22:0] fp_b_sig = io_b[22:0]; // @[src/main/scala/fudian/package.scala 61:18]
  wire  expNotZero = |fp_a_exp; // @[src/main/scala/fudian/package.scala 32:28]
  wire  expIsOnes = &fp_a_exp; // @[src/main/scala/fudian/package.scala 33:27]
  wire  sigNotZero = |fp_a_sig; // @[src/main/scala/fudian/package.scala 34:28]
  wire  decode_a_expIsZero = ~expNotZero; // @[src/main/scala/fudian/package.scala 37:27]
  wire  decode_a_sigIsZero = ~sigNotZero; // @[src/main/scala/fudian/package.scala 40:27]
  wire  decode_a_isSubnormal = decode_a_expIsZero & sigNotZero; // @[src/main/scala/fudian/package.scala 41:46]
  wire  decode_a_isInf = expIsOnes & decode_a_sigIsZero; // @[src/main/scala/fudian/package.scala 42:40]
  wire  decode_a_isZero = decode_a_expIsZero & decode_a_sigIsZero; // @[src/main/scala/fudian/package.scala 43:41]
  wire  decode_a_isNaN = expIsOnes & sigNotZero; // @[src/main/scala/fudian/package.scala 44:40]
  wire  decode_a_isSNaN = decode_a_isNaN & ~fp_a_sig[22]; // @[src/main/scala/fudian/package.scala 45:37]
  wire  decode_a_isQNaN = decode_a_isNaN & fp_a_sig[22]; // @[src/main/scala/fudian/package.scala 46:37]
  wire  expNotZero_1 = |fp_b_exp; // @[src/main/scala/fudian/package.scala 32:28]
  wire  expIsOnes_1 = &fp_b_exp; // @[src/main/scala/fudian/package.scala 33:27]
  wire  sigNotZero_1 = |fp_b_sig; // @[src/main/scala/fudian/package.scala 34:28]
  wire  decode_b_expIsZero = ~expNotZero_1; // @[src/main/scala/fudian/package.scala 37:27]
  wire  decode_b_sigIsZero = ~sigNotZero_1; // @[src/main/scala/fudian/package.scala 40:27]
  wire  decode_b_isSubnormal = decode_b_expIsZero & sigNotZero_1; // @[src/main/scala/fudian/package.scala 41:46]
  wire  decode_b_isInf = expIsOnes_1 & decode_b_sigIsZero; // @[src/main/scala/fudian/package.scala 42:40]
  wire  decode_b_isZero = decode_b_expIsZero & decode_b_sigIsZero; // @[src/main/scala/fudian/package.scala 43:41]
  wire  decode_b_isNaN = expIsOnes_1 & sigNotZero_1; // @[src/main/scala/fudian/package.scala 44:40]
  wire  decode_b_isSNaN = decode_b_isNaN & ~fp_b_sig[22]; // @[src/main/scala/fudian/package.scala 45:37]
  wire [7:0] _GEN_42 = {{7'd0}, decode_a_expIsZero}; // @[src/main/scala/fudian/package.scala 83:27]
  wire [7:0] raw_a_exp = fp_a_exp | _GEN_42; // @[src/main/scala/fudian/package.scala 83:27]
  wire [23:0] raw_a_sig = {expNotZero,fp_a_sig}; // @[src/main/scala/fudian/package.scala 84:23]
  wire [7:0] _GEN_43 = {{7'd0}, decode_b_expIsZero}; // @[src/main/scala/fudian/package.scala 83:27]
  wire [7:0] raw_b_exp = fp_b_exp | _GEN_43; // @[src/main/scala/fudian/package.scala 83:27]
  wire [23:0] raw_b_sig = {expNotZero_1,fp_b_sig}; // @[src/main/scala/fudian/package.scala 84:23]
  reg [5:0] state; // @[src/main/scala/fudian/FDIV.scala 173:22]
  reg  outValidReg; // @[src/main/scala/fudian/FDIV.scala 174:28]
  wire  in_fire = io_specialIO_in_ready & io_specialIO_in_valid; // @[src/main/scala/fudian/FDIV.scala 176:26]
  reg  aSubReg; // @[src/main/scala/fudian/FDIV.scala 197:26]
  reg  dSubReg; // @[src/main/scala/fudian/FDIV.scala 198:26]
  wire  _hasSubnormal_T = ~io_specialIO_isSqrt; // @[src/main/scala/fudian/FDIV.scala 199:31]
  wire  hasSubnormal = decode_a_isSubnormal | ~io_specialIO_isSqrt & decode_b_isSubnormal; // @[src/main/scala/fudian/FDIV.scala 199:27]
  reg  sqrtReg; // @[src/main/scala/fudian/FDIV.scala 200:26]
  reg [2:0] rmReg; // @[src/main/scala/fudian/FDIV.scala 201:24]
  reg  resSignReg; // @[src/main/scala/fudian/FDIV.scala 202:29]
  wire [5:0] _T_3 = {{1'd0}, state[5:1]}; // @[src/main/scala/fudian/FDIV.scala 210:20]
  wire [5:0] _T_5 = {{2'd0}, state[5:2]}; // @[src/main/scala/fudian/FDIV.scala 212:20]
  reg [8:0] aExp; // @[src/main/scala/fudian/FDIV.scala 236:23]
  wire [8:0] _sqrtFinalExp_T_1 = aExp - 9'h7f; // @[src/main/scala/fudian/FDIV.scala 264:36]
  wire  sqrtFinalExp_signBit = _sqrtFinalExp_T_1[8]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [1:0] _sqrtFinalExp_T_4 = sqrtFinalExp_signBit ? 2'h3 : 2'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [9:0] sqrtFinalExp = {_sqrtFinalExp_T_4,_sqrtFinalExp_T_1[8:1]}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire  divFinalExp_signBit = aExp[8]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [9:0] _divFinalExp_T = {divFinalExp_signBit,aExp}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  reg [8:0] dExp; // @[src/main/scala/fudian/FDIV.scala 238:23]
  wire  divFinalExp_signBit_1 = dExp[8]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [9:0] _divFinalExp_T_1 = {divFinalExp_signBit_1,dExp}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [9:0] _divFinalExp_T_2 = ~_divFinalExp_T_1; // @[src/main/scala/fudian/FDIV.scala 262:50]
  wire [9:0] _divFinalExp_T_4 = _divFinalExp_T + _divFinalExp_T_2; // @[src/main/scala/fudian/FDIV.scala 262:48]
  reg [23:0] aSigReg; // @[src/main/scala/fudian/FDIV.scala 230:26]
  reg [23:0] dSigReg; // @[src/main/scala/fudian/FDIV.scala 232:26]
  wire  sigCmp = aSigReg < dSigReg; // @[src/main/scala/fudian/FDIV.scala 260:24]
  wire  _divFinalExp_T_5 = ~sigCmp; // @[src/main/scala/fudian/FDIV.scala 262:81]
  wire [9:0] _GEN_46 = {{9'd0}, _divFinalExp_T_5}; // @[src/main/scala/fudian/FDIV.scala 262:78]
  wire [9:0] divFinalExp = _divFinalExp_T_4 + _GEN_46; // @[src/main/scala/fudian/FDIV.scala 262:78]
  wire [9:0] finalExp = sqrtReg ? sqrtFinalExp : divFinalExp; // @[src/main/scala/fudian/FDIV.scala 265:21]
  wire [9:0] _infRes_T = ~finalExp; // @[src/main/scala/fudian/FDIV.scala 268:17]
  wire [9:0] _infRes_T_2 = _infRes_T + 10'h80; // @[src/main/scala/fudian/FDIV.scala 268:27]
  wire  infRes = _infRes_T_2[9]; // @[src/main/scala/fudian/FDIV.scala 268:105]
  reg  inv; // @[src/main/scala/fudian/FDIV.scala 250:22]
  wire  _overflow_T = ~inv; // @[src/main/scala/fudian/FDIV.scala 273:28]
  reg  dz; // @[src/main/scala/fudian/FDIV.scala 252:21]
  wire  _overflow_T_2 = ~dz; // @[src/main/scala/fudian/FDIV.scala 273:36]
  reg  inf_div; // @[src/main/scala/fudian/FDIV.scala 255:26]
  wire  _overflow_T_4 = ~inf_div; // @[src/main/scala/fudian/FDIV.scala 273:43]
  wire  overflow = infRes & ~inv & ~dz & ~inf_div; // @[src/main/scala/fudian/FDIV.scala 273:40]
  wire [9:0] _zeroRes_T_1 = finalExp + 10'h97; // @[src/main/scala/fudian/FDIV.scala 267:27]
  wire  zeroRes = _zeroRes_T_1[9]; // @[src/main/scala/fudian/FDIV.scala 267:77]
  reg  zero_div; // @[src/main/scala/fudian/FDIV.scala 253:27]
  wire  _underflow_pre_T_4 = ~zero_div; // @[src/main/scala/fudian/FDIV.scala 274:49]
  reg  div_inf; // @[src/main/scala/fudian/FDIV.scala 254:26]
  wire  _underflow_pre_T_6 = ~div_inf; // @[src/main/scala/fudian/FDIV.scala 274:62]
  wire  underflow_pre = zeroRes & _overflow_T & _overflow_T_2 & ~zero_div & ~div_inf; // @[src/main/scala/fudian/FDIV.scala 274:59]
  wire  skipIter = overflow | underflow_pre | inv | dz | zeroRes | zero_div | div_inf | inf_div; // @[src/main/scala/fudian/FDIV.scala 283:88]
  wire [5:0] _state_T_13 = skipIter ? 6'h10 : 6'h8; // @[src/main/scala/fudian/FDIV.scala 213:17]
  wire [5:0] _T_7 = {{3'd0}, state[5:3]}; // @[src/main/scala/fudian/FDIV.scala 215:33]
  reg [3:0] iterNumReg; // @[src/main/scala/fudian/FDIV.scala 296:29]
  wire  finalIter = iterNumReg == 4'h0; // @[src/main/scala/fudian/FDIV.scala 298:27]
  wire [5:0] _T_10 = {{4'd0}, state[5:4]}; // @[src/main/scala/fudian/FDIV.scala 218:20]
  wire [5:0] _T_13 = {{5'd0}, state[5]}; // @[src/main/scala/fudian/FDIV.scala 221:20]
  wire [5:0] _GEN_5 = _T_13[0] ? 6'h1 : state; // @[src/main/scala/fudian/FDIV.scala 221:32 222:11 224:11]
  wire [5:0] _GEN_6 = _T_10[0] & io_specialIO_out_ready ? 6'h20 : _GEN_5; // @[src/main/scala/fudian/FDIV.scala 218:45 219:11]
  wire  _GEN_7 = _T_10[0] & io_specialIO_out_ready ? 1'h0 : outValidReg; // @[src/main/scala/fudian/FDIV.scala 218:45 220:17 174:28]
  wire [5:0] _GEN_8 = finalIter & _T_7[0] ? 6'h10 : _GEN_6; // @[src/main/scala/fudian/FDIV.scala 215:43 216:11]
  wire  _GEN_9 = finalIter & _T_7[0] | _GEN_7; // @[src/main/scala/fudian/FDIV.scala 215:43 217:17]
  wire [5:0] _GEN_10 = _T_5[0] ? _state_T_13 : _GEN_8; // @[src/main/scala/fudian/FDIV.scala 212:31 213:11]
  wire  _GEN_11 = _T_5[0] ? skipIter : _GEN_9; // @[src/main/scala/fudian/FDIV.scala 212:31 214:17]
  wire [54:0] _GEN_0 = {{31'd0}, aSigReg}; // @[src/main/scala/fudian/FDIV.scala 240:23]
  wire [54:0] _aSigNorm_T = _GEN_0 << aLZC_clz_io_out; // @[src/main/scala/fudian/FDIV.scala 240:23]
  wire [23:0] aSigNorm = _aSigNorm_T[23:0]; // @[src/main/scala/fudian/FDIV.scala 229:22 240:12]
  wire  _aSigReg_T_7 = state[0] | _T_3[0]; // @[src/main/scala/fudian/FDIV.scala 230:82]
  wire [54:0] _GEN_1 = {{31'd0}, dSigReg}; // @[src/main/scala/fudian/FDIV.scala 242:23]
  wire [54:0] _dSigNorm_T = _GEN_1 << dLZC_clz_io_out; // @[src/main/scala/fudian/FDIV.scala 242:23]
  wire [23:0] dSigNorm = _dSigNorm_T[23:0]; // @[src/main/scala/fudian/FDIV.scala 231:22 242:12]
  wire [8:0] _GEN_53 = {{4'd0}, aLZC_clz_io_out}; // @[src/main/scala/fudian/FDIV.scala 243:19]
  wire [8:0] aExpFix = aExp - _GEN_53; // @[src/main/scala/fudian/FDIV.scala 243:19]
  wire [8:0] _GEN_55 = {{4'd0}, dLZC_clz_io_out}; // @[src/main/scala/fudian/FDIV.scala 244:19]
  wire [8:0] dExpFix = dExp - _GEN_55; // @[src/main/scala/fudian/FDIV.scala 244:19]
  wire  _inv_T = ~decode_a_isZero; // @[src/main/scala/fudian/FDIV.scala 250:49]
  wire  _inv_T_5 = decode_a_isInf & decode_b_isInf | decode_b_isZero & decode_a_isZero; // @[src/main/scala/fudian/FDIV.scala 250:121]
  reg  inv_flag; // @[src/main/scala/fudian/FDIV.scala 251:27]
  wire  sqrtShift = ~aExp[0]; // @[src/main/scala/fudian/FDIV.scala 263:19]
  wire [9:0] _subRes_T_1 = finalExp + 10'h7e; // @[src/main/scala/fudian/FDIV.scala 269:26]
  wire  subRes = _subRes_T_1[9] & ~zeroRes; // @[src/main/scala/fudian/FDIV.scala 269:79]
  reg  subResReg; // @[src/main/scala/fudian/FDIV.scala 271:28]
  wire  inexact_pre = _underflow_pre_T_4 & _overflow_T & _overflow_T_2 & _underflow_pre_T_6 & _overflow_T_4; // @[src/main/scala/fudian/FDIV.scala 275:58]
  wire  _special_fflags_T_3 = dz & _overflow_T & _overflow_T_4; // @[src/main/scala/fudian/FDIV.scala 277:59]
  wire [4:0] _special_fflags_T_4 = {inv_flag,_special_fflags_T_3,overflow,underflow_pre,inexact_pre}; // @[src/main/scala/fudian/FDIV.scala 277:37]
  reg [4:0] special_fflags; // @[src/main/scala/fudian/FDIV.scala 277:33]
  reg [7:0] special_exp; // @[src/main/scala/fudian/FDIV.scala 279:30]
  reg [22:0] special_sig; // @[src/main/scala/fudian/FDIV.scala 280:30]
  reg  skipIterReg; // @[src/main/scala/fudian/FDIV.scala 284:30]
  wire [9:0] resultSigBits = subRes ? _zeroRes_T_1 : 10'h19; // @[src/main/scala/fudian/FDIV.scala 289:26]
  reg  needShiftReg; // @[src/main/scala/fudian/FDIV.scala 292:31]
  reg  oddIterReg; // @[src/main/scala/fudian/FDIV.scala 293:29]
  wire [9:0] _iterNumInit_T_1 = resultSigBits - 10'h1; // @[src/main/scala/fudian/FDIV.scala 295:49]
  wire [8:0] iterNumInit = sqrtReg ? _iterNumInit_T_1[9:1] : {{1'd0}, resultSigBits[9:2]}; // @[src/main/scala/fudian/FDIV.scala 295:24]
  wire [3:0] _iterNum_T_3 = iterNumReg - 4'h1; // @[src/main/scala/fudian/FDIV.scala 297:58]
  wire [8:0] _iterNum_T_4 = _T_5[0] ? iterNumInit : {{5'd0}, _iterNum_T_3}; // @[src/main/scala/fudian/FDIV.scala 297:17]
  wire [3:0] iterNum = _iterNum_T_4[3:0]; // @[src/main/scala/fudian/FDIV.scala 294:21 297:11]
  wire [24:0] _sqrtModule_io_a_T_1 = {1'h0,aSigReg}; // @[src/main/scala/fudian/FDIV.scala 309:41]
  wire [24:0] _sqrtModule_io_a_T_2 = {aSigReg,1'h0}; // @[src/main/scala/fudian/FDIV.scala 309:65]
  wire [25:0] quotIter = sqrtReg ? sqrtModule_io_res : divModule_io_quot; // @[src/main/scala/fudian/FDIV.scala 313:18]
  wire [25:0] quotM1Iter = sqrtReg ? sqrtModule_io_resM1 : divModule_io_quotM1; // @[src/main/scala/fudian/FDIV.scala 314:20]
  wire  r_signBit = sqrtModule_io_rem[26]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [1:0] _r_T_1 = r_signBit ? 2'h3 : 2'h0; // @[src/main/scala/fudian/FDIV.scala 131:46]
  wire [28:0] _r_T_2 = {_r_T_1,sqrtModule_io_rem}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire  r_signBit_1 = divModule_io_rem[27]; // @[src/main/scala/fudian/FDIV.scala 130:20]
  wire [28:0] _r_T_3 = {r_signBit_1,divModule_io_rem}; // @[src/main/scala/fudian/FDIV.scala 131:41]
  wire [28:0] r = sqrtReg ? _r_T_2 : _r_T_3; // @[src/main/scala/fudian/FDIV.scala 317:14]
  wire [25:0] qFinal = r[28] ? quotM1Iter : quotIter; // @[src/main/scala/fudian/FDIV.scala 318:19]
  wire [9:0] _resExp_T_1 = finalExp + 10'h7f; // @[src/main/scala/fudian/FDIV.scala 328:45]
  wire [9:0] _resExp_T_2 = subResReg ? 10'h0 : _resExp_T_1; // @[src/main/scala/fudian/FDIV.scala 328:19]
  wire [7:0] resExp = _resExp_T_2[7:0]; // @[src/main/scala/fudian/FDIV.scala 328:78]
  wire  uf = ~(|resExp) & rounder_io_inexact; // @[src/main/scala/fudian/FDIV.scala 330:24]
  wire  of = &resExp; // @[src/main/scala/fudian/FDIV.scala 331:19]
  wire [4:0] normal_fflags = {2'h0,of,uf,rounder_io_inexact}; // @[src/main/scala/fudian/FDIV.scala 332:26]
  wire  _noInf_T_1 = rmReg == 3'h2; // @[src/main/scala/fudian/FDIV.scala 336:40]
  wire  _noInf_T_2 = ~resSignReg; // @[src/main/scala/fudian/FDIV.scala 336:51]
  wire  _noInf_T_5 = rmReg == 3'h3; // @[src/main/scala/fudian/FDIV.scala 336:74]
  wire  noInf = (rmReg == 3'h1 | rmReg == 3'h2 & ~resSignReg | rmReg == 3'h3 & resSignReg) & special_fflags[2]; // @[src/main/scala/fudian/FDIV.scala 336:98]
  wire  noZero = (_noInf_T_1 & resSignReg | _noInf_T_5 & _noInf_T_2) & special_fflags[1]; // @[src/main/scala/fudian/FDIV.scala 337:82]
  wire  _combinedExp_T = noInf | noZero; // @[src/main/scala/fudian/FDIV.scala 341:31]
  wire [7:0] _combinedExp_T_4 = resExp + 8'h1; // @[src/main/scala/fudian/FDIV.scala 343:85]
  wire [22:0] _combinedSig_T_3 = rounder_io_in; // @[src/main/scala/fudian/FDIV.scala 346:91]
  wire [22:0] _combinedSig_T_4 = rounder_io_out; // @[src/main/scala/fudian/FDIV.scala 346:125]
  reg [7:0] combinedExpReg; // @[src/main/scala/fudian/FDIV.scala 347:33]
  reg [22:0] combinedSigReg; // @[src/main/scala/fudian/FDIV.scala 348:33]
  reg [4:0] combinedFFlagsReg; // @[src/main/scala/fudian/FDIV.scala 349:36]
  reg  combinedSignReg; // @[src/main/scala/fudian/FDIV.scala 350:34]
  wire [8:0] io_result_hi = {combinedSignReg,combinedExpReg}; // @[src/main/scala/fudian/FDIV.scala 355:19]
  CLZ aLZC_clz ( // @[src/main/scala/fudian/utils/CLZ.scala 22:21]
    .io_in(aLZC_clz_io_in),
    .io_out(aLZC_clz_io_out)
  );
  CLZ dLZC_clz ( // @[src/main/scala/fudian/utils/CLZ.scala 22:21]
    .io_in(dLZC_clz_io_in),
    .io_out(dLZC_clz_io_out)
  );
  DivIterModule divModule ( // @[src/main/scala/fudian/FDIV.scala 301:25]
    .clock(divModule_clock),
    .io_a(divModule_io_a),
    .io_d(divModule_io_d),
    .io_state(divModule_io_state),
    .io_lastIterDoHalf(divModule_io_lastIterDoHalf),
    .io_sigCmp(divModule_io_sigCmp),
    .io_rem(divModule_io_rem),
    .io_quot(divModule_io_quot),
    .io_quotM1(divModule_io_quotM1)
  );
  SqrtIterModule sqrtModule ( // @[src/main/scala/fudian/FDIV.scala 308:26]
    .clock(sqrtModule_clock),
    .io_a(sqrtModule_io_a),
    .io_state(sqrtModule_io_state),
    .io_rem(sqrtModule_io_rem),
    .io_res(sqrtModule_io_res),
    .io_resM1(sqrtModule_io_resM1)
  );
  RoundingUnit rounder ( // @[src/main/scala/fudian/FDIV.scala 321:23]
    .io_in(rounder_io_in),
    .io_roundIn(rounder_io_roundIn),
    .io_stickyIn(rounder_io_stickyIn),
    .io_signIn(rounder_io_signIn),
    .io_rm(rounder_io_rm),
    .io_out(rounder_io_out),
    .io_inexact(rounder_io_inexact),
    .io_cout(rounder_io_cout)
  );
  assign io_result = {io_result_hi,combinedSigReg}; // @[src/main/scala/fudian/FDIV.scala 355:19]
  assign io_fflags = combinedFFlagsReg; // @[src/main/scala/fudian/FDIV.scala 356:13]
  assign io_specialIO_in_ready = state[0]; // @[src/main/scala/fudian/FDIV.scala 177:20]
  assign io_specialIO_out_valid = outValidReg; // @[src/main/scala/fudian/FDIV.scala 178:13]
  assign aLZC_clz_io_in = aSigReg; // @[src/main/scala/fudian/utils/CLZ.scala 23:15]
  assign dLZC_clz_io_in = dSigReg; // @[src/main/scala/fudian/utils/CLZ.scala 23:15]
  assign divModule_clock = clock;
  assign divModule_io_a = aSigReg; // @[src/main/scala/fudian/FDIV.scala 302:18]
  assign divModule_io_d = dSigReg; // @[src/main/scala/fudian/FDIV.scala 303:18]
  assign divModule_io_state = {_T_7[0],_T_5[0]}; // @[src/main/scala/fudian/FDIV.scala 304:28]
  assign divModule_io_lastIterDoHalf = oddIterReg & finalIter; // @[src/main/scala/fudian/FDIV.scala 305:45]
  assign divModule_io_sigCmp = aSigReg < dSigReg; // @[src/main/scala/fudian/FDIV.scala 260:24]
  assign sqrtModule_clock = clock;
  assign sqrtModule_io_a = ~sqrtShift ? _sqrtModule_io_a_T_1 : _sqrtModule_io_a_T_2; // @[src/main/scala/fudian/FDIV.scala 309:25]
  assign sqrtModule_io_state = {_T_7[0],_T_5[0]}; // @[src/main/scala/fudian/FDIV.scala 310:29]
  assign rounder_io_in = needShiftReg ? qFinal[24:2] : qFinal[23:1]; // @[src/main/scala/fudian/FDIV.scala 322:23]
  assign rounder_io_roundIn = needShiftReg ? qFinal[1] : qFinal[0]; // @[src/main/scala/fudian/FDIV.scala 320:18]
  assign rounder_io_stickyIn = |r | needShiftReg & qFinal[0]; // @[src/main/scala/fudian/FDIV.scala 319:24]
  assign rounder_io_signIn = resSignReg; // @[src/main/scala/fudian/FDIV.scala 325:21]
  assign rounder_io_rm = rmReg; // @[src/main/scala/fudian/FDIV.scala 326:17]
  always @(posedge clock) begin
    if (reset) begin // @[src/main/scala/fudian/FDIV.scala 173:22]
      state <= 6'h1; // @[src/main/scala/fudian/FDIV.scala 173:22]
    end else if (io_specialIO_kill) begin // @[src/main/scala/fudian/FDIV.scala 205:27]
      state <= 6'h1; // @[src/main/scala/fudian/FDIV.scala 206:11]
    end else if (state[0] & in_fire) begin // @[src/main/scala/fudian/FDIV.scala 208:41]
      if (hasSubnormal) begin // @[src/main/scala/fudian/FDIV.scala 209:17]
        state <= 6'h2;
      end else begin
        state <= 6'h4;
      end
    end else if (_T_3[0]) begin // @[src/main/scala/fudian/FDIV.scala 210:31]
      state <= 6'h4; // @[src/main/scala/fudian/FDIV.scala 211:11]
    end else begin
      state <= _GEN_10;
    end
    if (reset) begin // @[src/main/scala/fudian/FDIV.scala 174:28]
      outValidReg <= 1'h0; // @[src/main/scala/fudian/FDIV.scala 174:28]
    end else if (io_specialIO_kill) begin // @[src/main/scala/fudian/FDIV.scala 205:27]
      outValidReg <= 1'h0; // @[src/main/scala/fudian/FDIV.scala 207:17]
    end else if (!(state[0] & in_fire)) begin // @[src/main/scala/fudian/FDIV.scala 208:41]
      if (!(_T_3[0])) begin // @[src/main/scala/fudian/FDIV.scala 210:31]
        outValidReg <= _GEN_11;
      end
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 197:26]
      aSubReg <= decode_a_isSubnormal; // @[src/main/scala/fudian/FDIV.scala 197:26]
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 198:26]
      dSubReg <= decode_b_isSubnormal; // @[src/main/scala/fudian/FDIV.scala 198:26]
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 200:26]
      sqrtReg <= io_specialIO_isSqrt; // @[src/main/scala/fudian/FDIV.scala 200:26]
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 201:24]
      rmReg <= io_rm; // @[src/main/scala/fudian/FDIV.scala 201:24]
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 202:29]
      if (io_specialIO_isSqrt) begin // @[src/main/scala/fudian/FDIV.scala 202:33]
        resSignReg <= decode_a_isZero & fp_a_sign;
      end else begin
        resSignReg <= fp_a_sign ^ fp_b_sign;
      end
    end
    if (state[0] | _T_3[0] & aSubReg) begin // @[src/main/scala/fudian/FDIV.scala 236:23]
      if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 236:27]
        aExp <= {{1'd0}, raw_a_exp};
      end else begin
        aExp <= aExpFix;
      end
    end
    if (state[0] | _T_3[0] & dSubReg) begin // @[src/main/scala/fudian/FDIV.scala 238:23]
      if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 238:27]
        dExp <= {{1'd0}, raw_b_exp};
      end else begin
        dExp <= dExpFix;
      end
    end
    if (state[0] | _T_3[0]) begin // @[src/main/scala/fudian/FDIV.scala 230:26]
      if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 230:30]
        aSigReg <= raw_a_sig;
      end else begin
        aSigReg <= aSigNorm;
      end
    end
    if (_aSigReg_T_7) begin // @[src/main/scala/fudian/FDIV.scala 232:26]
      if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 232:30]
        dSigReg <= raw_b_sig;
      end else begin
        dSigReg <= dSigNorm;
      end
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 250:22]
      if (io_specialIO_isSqrt) begin // @[src/main/scala/fudian/FDIV.scala 250:26]
        inv <= fp_a_sign & ~decode_a_isZero | decode_a_isNaN;
      end else begin
        inv <= decode_a_isInf & decode_b_isInf | decode_b_isZero & decode_a_isZero | decode_a_isNaN | decode_b_isNaN;
      end
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 252:21]
      dz <= decode_b_isZero & _inv_T & _hasSubnormal_T; // @[src/main/scala/fudian/FDIV.scala 252:21]
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 255:26]
      if (io_specialIO_isSqrt) begin // @[src/main/scala/fudian/FDIV.scala 255:30]
        inf_div <= decode_a_isInf;
      end else begin
        inf_div <= decode_a_isInf & ~decode_b_isInf;
      end
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 253:27]
      zero_div <= decode_a_isZero & (~decode_b_isZero | io_specialIO_isSqrt); // @[src/main/scala/fudian/FDIV.scala 253:27]
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 254:26]
      div_inf <= _hasSubnormal_T & decode_b_isInf & ~decode_a_isInf; // @[src/main/scala/fudian/FDIV.scala 254:26]
    end
    if (_T_5[0] | _T_7[0]) begin // @[src/main/scala/fudian/FDIV.scala 296:29]
      iterNumReg <= iterNum; // @[src/main/scala/fudian/FDIV.scala 296:29]
    end
    if (state[0]) begin // @[src/main/scala/fudian/FDIV.scala 251:27]
      if (io_specialIO_isSqrt) begin // @[src/main/scala/fudian/FDIV.scala 251:31]
        inv_flag <= fp_a_sign & ~decode_a_isQNaN & _inv_T | decode_a_isSNaN;
      end else begin
        inv_flag <= _inv_T_5 | decode_a_isSNaN | decode_b_isSNaN;
      end
    end
    if (_T_5[0]) begin // @[src/main/scala/fudian/FDIV.scala 271:28]
      subResReg <= subRes; // @[src/main/scala/fudian/FDIV.scala 271:28]
    end
    if (_T_5[0]) begin // @[src/main/scala/fudian/FDIV.scala 277:33]
      special_fflags <= _special_fflags_T_4; // @[src/main/scala/fudian/FDIV.scala 277:33]
    end
    if (_T_5[0]) begin // @[src/main/scala/fudian/FDIV.scala 279:30]
      if (inv | overflow | dz | inf_div) begin // @[src/main/scala/fudian/FDIV.scala 279:34]
        special_exp <= 8'hff;
      end else begin
        special_exp <= 8'h0;
      end
    end
    if (_T_5[0]) begin // @[src/main/scala/fudian/FDIV.scala 280:30]
      if (inv) begin // @[src/main/scala/fudian/FDIV.scala 280:34]
        special_sig <= 23'h400000;
      end else begin
        special_sig <= 23'h0;
      end
    end
    if (_T_5[0]) begin // @[src/main/scala/fudian/FDIV.scala 284:30]
      skipIterReg <= skipIter; // @[src/main/scala/fudian/FDIV.scala 284:30]
    end
    if (_T_5[0]) begin // @[src/main/scala/fudian/FDIV.scala 292:31]
      if (sqrtReg) begin // @[src/main/scala/fudian/FDIV.scala 291:22]
        needShiftReg <= resultSigBits[0];
      end else begin
        needShiftReg <= ~resultSigBits[0];
      end
    end
    if (_T_5[0]) begin // @[src/main/scala/fudian/FDIV.scala 293:29]
      oddIterReg <= ~resultSigBits[1]; // @[src/main/scala/fudian/FDIV.scala 293:29]
    end
    if (_T_10[0]) begin // @[src/main/scala/fudian/FDIV.scala 347:33]
      if (noInf | noZero) begin // @[src/main/scala/fudian/FDIV.scala 341:24]
        if (noInf) begin // @[src/main/scala/fudian/FDIV.scala 339:25]
          combinedExpReg <= 8'hfe;
        end else begin
          combinedExpReg <= 8'h0;
        end
      end else if (skipIterReg) begin // @[src/main/scala/fudian/FDIV.scala 342:8]
        combinedExpReg <= special_exp;
      end else if (rounder_io_cout & resExp != 8'hfe) begin // @[src/main/scala/fudian/FDIV.scala 343:10]
        combinedExpReg <= _combinedExp_T_4;
      end else begin
        combinedExpReg <= resExp;
      end
    end
    if (_T_10[0]) begin // @[src/main/scala/fudian/FDIV.scala 348:33]
      if (_combinedExp_T) begin // @[src/main/scala/fudian/FDIV.scala 344:24]
        if (noInf) begin // @[src/main/scala/fudian/FDIV.scala 338:25]
          combinedSigReg <= 23'h7fffff;
        end else begin
          combinedSigReg <= 23'h1;
        end
      end else if (skipIterReg) begin // @[src/main/scala/fudian/FDIV.scala 345:8]
        combinedSigReg <= special_sig;
      end else if (rounder_io_cout & resExp == 8'hfe) begin // @[src/main/scala/fudian/FDIV.scala 346:10]
        combinedSigReg <= _combinedSig_T_3;
      end else begin
        combinedSigReg <= _combinedSig_T_4;
      end
    end
    if (_T_10[0]) begin // @[src/main/scala/fudian/FDIV.scala 349:36]
      if (skipIterReg) begin // @[src/main/scala/fudian/FDIV.scala 333:27]
        combinedFFlagsReg <= special_fflags;
      end else begin
        combinedFFlagsReg <= normal_fflags;
      end
    end
    if (_T_10[0]) begin // @[src/main/scala/fudian/FDIV.scala 350:34]
      if (inv) begin // @[src/main/scala/fudian/FDIV.scala 278:35]
        combinedSignReg <= 1'h0;
      end else begin
        combinedSignReg <= resSignReg;
      end
    end
    `ifndef SYNTHESIS
    `ifdef PRINTF_COND
      if (`PRINTF_COND) begin
    `endif
        if (~reset & ~(outValidReg == _T_10[0])) begin
          $fwrite(32'h80000002,"Assertion failed\n    at FDIV.scala:227 assert(outValidReg === state(s_post_0))\n"); // @[src/main/scala/fudian/FDIV.scala 227:9]
        end
    `ifdef PRINTF_COND
      end
    `endif
    `endif // SYNTHESIS
    `ifndef SYNTHESIS
    `ifdef STOP_COND
      if (`STOP_COND) begin
    `endif
        if (~reset & ~(outValidReg == _T_10[0])) begin
          $fatal; // @[src/main/scala/fudian/FDIV.scala 227:9]
        end
    `ifdef STOP_COND
      end
    `endif
    `endif // SYNTHESIS
  end
// Register and memory initialization
`ifdef RANDOMIZE_GARBAGE_ASSIGN
`define RANDOMIZE
`endif
`ifdef RANDOMIZE_INVALID_ASSIGN
`define RANDOMIZE
`endif
`ifdef RANDOMIZE_REG_INIT
`define RANDOMIZE
`endif
`ifdef RANDOMIZE_MEM_INIT
`define RANDOMIZE
`endif
`ifndef RANDOM
`define RANDOM $random
`endif
`ifdef RANDOMIZE_MEM_INIT
  integer initvar;
`endif
`ifndef SYNTHESIS
`ifdef FIRRTL_BEFORE_INITIAL
`FIRRTL_BEFORE_INITIAL
`endif
initial begin
  `ifdef RANDOMIZE
    `ifdef INIT_RANDOM
      `INIT_RANDOM
    `endif
    `ifndef VERILATOR
      `ifdef RANDOMIZE_DELAY
        #`RANDOMIZE_DELAY begin end
      `else
        #0.002 begin end
      `endif
    `endif
`ifdef RANDOMIZE_REG_INIT
  _RAND_0 = {1{`RANDOM}};
  state = _RAND_0[5:0];
  _RAND_1 = {1{`RANDOM}};
  outValidReg = _RAND_1[0:0];
  _RAND_2 = {1{`RANDOM}};
  aSubReg = _RAND_2[0:0];
  _RAND_3 = {1{`RANDOM}};
  dSubReg = _RAND_3[0:0];
  _RAND_4 = {1{`RANDOM}};
  sqrtReg = _RAND_4[0:0];
  _RAND_5 = {1{`RANDOM}};
  rmReg = _RAND_5[2:0];
  _RAND_6 = {1{`RANDOM}};
  resSignReg = _RAND_6[0:0];
  _RAND_7 = {1{`RANDOM}};
  aExp = _RAND_7[8:0];
  _RAND_8 = {1{`RANDOM}};
  dExp = _RAND_8[8:0];
  _RAND_9 = {1{`RANDOM}};
  aSigReg = _RAND_9[23:0];
  _RAND_10 = {1{`RANDOM}};
  dSigReg = _RAND_10[23:0];
  _RAND_11 = {1{`RANDOM}};
  inv = _RAND_11[0:0];
  _RAND_12 = {1{`RANDOM}};
  dz = _RAND_12[0:0];
  _RAND_13 = {1{`RANDOM}};
  inf_div = _RAND_13[0:0];
  _RAND_14 = {1{`RANDOM}};
  zero_div = _RAND_14[0:0];
  _RAND_15 = {1{`RANDOM}};
  div_inf = _RAND_15[0:0];
  _RAND_16 = {1{`RANDOM}};
  iterNumReg = _RAND_16[3:0];
  _RAND_17 = {1{`RANDOM}};
  inv_flag = _RAND_17[0:0];
  _RAND_18 = {1{`RANDOM}};
  subResReg = _RAND_18[0:0];
  _RAND_19 = {1{`RANDOM}};
  special_fflags = _RAND_19[4:0];
  _RAND_20 = {1{`RANDOM}};
  special_exp = _RAND_20[7:0];
  _RAND_21 = {1{`RANDOM}};
  special_sig = _RAND_21[22:0];
  _RAND_22 = {1{`RANDOM}};
  skipIterReg = _RAND_22[0:0];
  _RAND_23 = {1{`RANDOM}};
  needShiftReg = _RAND_23[0:0];
  _RAND_24 = {1{`RANDOM}};
  oddIterReg = _RAND_24[0:0];
  _RAND_25 = {1{`RANDOM}};
  combinedExpReg = _RAND_25[7:0];
  _RAND_26 = {1{`RANDOM}};
  combinedSigReg = _RAND_26[22:0];
  _RAND_27 = {1{`RANDOM}};
  combinedFFlagsReg = _RAND_27[4:0];
  _RAND_28 = {1{`RANDOM}};
  combinedSignReg = _RAND_28[0:0];
`endif // RANDOMIZE_REG_INIT
  `endif // RANDOMIZE
end // initial
`ifdef FIRRTL_AFTER_INITIAL
`FIRRTL_AFTER_INITIAL
`endif
`endif // SYNTHESIS
endmodule
