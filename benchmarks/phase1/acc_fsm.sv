// Multi-cycle sequential accumulator FSM (SystemVerilog) for Phase 1 validation
module acc_fsm (
    input  logic        clk,
    input  logic        rst,
    input  logic        start,
    input  logic [15:0] data_in,
    input  logic [3:0]  count_in,
    output logic [31:0] acc_out,
    output logic        done,
    output logic        busy
);
    typedef enum logic [1:0] {
        IDLE  = 2'd0,
        ACCUM = 2'd1,
        DONE  = 2'd2
    } state_t;

    state_t state;
    logic [3:0]  rem;
    logic [31:0] acc;

    always_ff @(posedge clk) begin
        if (rst) begin
            state <= IDLE;
            rem   <= 4'd0;
            acc   <= 32'd0;
        end else begin
            case (state)
                IDLE: begin
                    if (start) begin
                        acc <= 32'd0;
                        if (count_in == 4'd0) begin
                            rem   <= 4'd0;
                            state <= DONE;
                        end else begin
                            rem   <= count_in;
                            state <= ACCUM;
                        end
                    end
                end
                ACCUM: begin
                    acc <= acc + {{16{data_in[15]}}, data_in};
                    if (rem == 4'd1) begin
                        rem   <= 4'd0;
                        state <= DONE;
                    end else begin
                        rem <= rem - 4'd1;
                    end
                end
                DONE: begin
                    state <= IDLE;
                end
                default: begin
                    state <= IDLE;
                end
            endcase
        end
    end

    assign acc_out = acc;
    assign done    = (state == DONE);
    assign busy    = (state == ACCUM);
endmodule
