// Phase 2 controlled benchmark (Verilog): 8-bit multi-cycle shift-and-add multiplier.
// Computes product = a * b over 8 synchronous cycles after `start` is asserted.
module shift_add_mul (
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

    assign product = acc;

    always @(posedge clk) begin
        if (rst) begin
            busy   <= 1'b0;
            done   <= 1'b0;
            cnt    <= 4'd0;
            acc    <= 16'd0;
            mcand  <= 16'd0;
            mplier <= 8'd0;
        end else if (busy) begin
            if (mplier[0]) begin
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
            busy   <= 1'b1;
            done   <= 1'b0;
            cnt    <= 4'd8;
            acc    <= 16'd0;
            mcand  <= {8'd0, a};
            mplier <= b;
        end else begin
            done <= 1'b0;
        end
    end
endmodule
