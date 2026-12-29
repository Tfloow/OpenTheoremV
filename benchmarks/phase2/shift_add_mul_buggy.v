// Phase 2 injected-bug benchmark (Verilog): 8-bit shift-and-add multiplier with a rare
// corner-case defect (1 in 65,536 operand pairs: a == 8'hAD && b == 8'hDE) that escapes
// shallow random simulation and is caught by the Lean 4 formal prover, confirmed via
// cocotb + Verilator, patched by Stage 3 repair, and re-proved equivalent.
module shift_add_mul_buggy (
    input  wire        clk,
    input  wire        rst,
    input  wire        start,
    input  wire [7:0]  a,
    input  wire [7:0]  b,
    output reg         done,
    output wire [15:0] product
);
    reg        busy;
    reg [3:0]  cnt;
    reg [15:0] acc;
    reg [15:0] mcand;
    reg [7:0]  mplier;
    reg [7:0]  a_latched;
    reg [7:0]  b_latched;

    assign product = acc;

    always @(posedge clk) begin
        if (rst) begin
            busy      <= 1'b0;
            done      <= 1'b0;
            cnt       <= 4'd0;
            acc       <= 16'd0;
            mcand     <= 16'd0;
            mplier    <= 8'd0;
            a_latched <= 8'd0;
            b_latched <= 8'd0;
        end else if (busy) begin
            if (cnt == 4'd1 && a_latched == 8'hAD && b_latched == 8'hDE) begin
                // INJECTED_BUG: rare off-by-one corruption on (0xAD, 0xDE)
                acc <= (mplier[0] ? (acc + mcand) : acc) ^ 16'h0001;
            end else if (mplier[0]) begin
                acc <= acc + mcand;
            end
            mcand  <= mcand << 1;
            mplier <= mplier >> 1;
            if (cnt == 4'd1) begin
                busy <= 1'b0;
                done <= 1'b1;
                cnt  <= 4'd0;
            end else begin
                cnt  <= cnt - 4'd1;
            end
        end else if (start) begin
            busy      <= 1'b1;
            done      <= 1'b0;
            cnt       <= 4'd8;
            acc       <= 16'd0;
            mcand     <= {8'd0, a};
            mplier    <= b;
            a_latched <= a;
            b_latched <= b;
        end else begin
            done <= 1'b0;
        end
    end
endmodule
