module l2_axi_bus_interface (
	clk,
	reset,
	m_awaddr,
	m_awlen,
	m_awsize,
	m_awburst,
	m_awcache,
	m_awvalid,
	s_awready,
	m_wdata,
	m_wstrb,
	m_wlast,
	m_wvalid,
	s_wready,
	s_bvalid,
	m_bready,
	m_araddr,
	m_arlen,
	m_arsize,
	m_arburst,
	m_arcache,
	m_arvalid,
	s_arready,
	s_rdata,
	s_rvalid,
	m_rready,
	l2bi_request_valid,
	l2bi_request,
	l2bi_data_from_memory,
	l2bi_stall,
	l2bi_collided_miss,
	l2r_needs_writeback,
	l2r_writeback_tag,
	l2r_data,
	l2r_l2_fill,
	l2r_restarted_flush,
	l2r_cache_hit,
	l2r_request_valid,
	l2r_request,
	l2bi_perf_l2_writeback
);
	reg _sv2v_0;
	input clk;
	input reset;
	localparam defines_AXI_ADDR_WIDTH = 32;
	output reg [31:0] m_awaddr;
	output wire [7:0] m_awlen;
	output wire [2:0] m_awsize;
	output wire [1:0] m_awburst;
	output wire [3:0] m_awcache;
	output reg m_awvalid;
	input s_awready;
	output reg [31:0] m_wdata;
	output wire [3:0] m_wstrb;
	output reg m_wlast;
	output reg m_wvalid;
	input s_wready;
	input s_bvalid;
	output wire m_bready;
	output reg [31:0] m_araddr;
	output wire [7:0] m_arlen;
	output wire [2:0] m_arsize;
	output wire [1:0] m_arburst;
	output wire [3:0] m_arcache;
	output reg m_arvalid;
	input s_arready;
	input [31:0] s_rdata;
	input s_rvalid;
	output reg m_rready;
	output reg l2bi_request_valid;
	localparam defines_NUM_VECTOR_LANES = 16;
	localparam defines_CACHE_LINE_BYTES = 64;
	localparam defines_CACHE_LINE_BITS = 512;
	localparam defines_CACHE_LINE_OFFSET_WIDTH = 6;
	output reg [611:0] l2bi_request;
	output wire [511:0] l2bi_data_from_memory;
	output wire l2bi_stall;
	output wire l2bi_collided_miss;
	input l2r_needs_writeback;
	input wire [17:0] l2r_writeback_tag;
	input wire [511:0] l2r_data;
	input l2r_l2_fill;
	input l2r_restarted_flush;
	input l2r_cache_hit;
	input l2r_request_valid;
	input wire [611:0] l2r_request;
	output reg l2bi_perf_l2_writeback;
	localparam FIFO_SIZE = 8;
	localparam L2REQ_LATENCY = 4;
	localparam BURST_BEATS = 16;
	localparam BURST_OFFSET_WIDTH = 4;
	wire [25:0] miss_addr;
	wire [25:0] writeback_address;
	wire enqueue_writeback_request;
	wire enqueue_fill_request;
	wire duplicate_request;
	wire [511:0] writeback_data;
	wire [31:0] writeback_lanes [0:15];
	wire writeback_fifo_empty;
	wire fill_queue_empty;
	wire fill_request_pending;
	wire writeback_pending;
	reg writeback_complete;
	wire writeback_fifo_almost_full;
	wire fill_queue_almost_full;
	reg [31:0] state_ff;
	reg [31:0] state_nxt;
	reg [3:0] burst_offset_ff;
	reg [3:0] burst_offset_nxt;
	reg [31:0] fill_buffer [0:15];
	reg restart_flush_request;
	reg fill_dequeue_en;
	wire [611:0] lmq_out_request;
	wire [544:0] writeback_fifo_in;
	wire [544:0] writeback_fifo_out;
	assign miss_addr = l2r_request[601-:26];
	assign enqueue_writeback_request = (l2r_request_valid && l2r_needs_writeback) && ((((l2r_request[605-:3] == 3'd4) && l2r_cache_hit) && !l2r_restarted_flush) || l2r_l2_fill);
	assign enqueue_fill_request = ((l2r_request_valid && !l2r_cache_hit) && !l2r_l2_fill) && ((((l2r_request[605-:3] == 3'd0) || (l2r_request[605-:3] == 3'd2)) || (l2r_request[605-:3] == 3'd1)) || (l2r_request[605-:3] == 3'd3));
	assign writeback_pending = !writeback_fifo_empty;
	assign fill_request_pending = !fill_queue_empty;
	l2_cache_pending_miss_cam l2_cache_pending_miss_cam(
		.request_valid(l2r_request_valid),
		.request_addr({miss_addr[25-:18], miss_addr[7-:8]}),
		.clk(clk),
		.reset(reset),
		.enqueue_fill_request(enqueue_fill_request),
		.l2r_l2_fill(l2r_l2_fill),
		.duplicate_request(duplicate_request)
	);
	assign writeback_fifo_in[544-:26] = {l2r_writeback_tag, miss_addr[7-:8]};
	assign writeback_fifo_in[518-:512] = l2r_data;
	assign writeback_fifo_in[6] = l2r_request[605-:3] == 3'd4;
	assign writeback_fifo_in[5-:4] = l2r_request[611-:4];
	assign writeback_fifo_in[1-:2] = l2r_request[607-:2];
	sync_fifo #(
		.WIDTH(545),
		.SIZE(FIFO_SIZE),
		.ALMOST_FULL_THRESHOLD(4)
	) pending_writeback_fifo(
		.clk(clk),
		.reset(reset),
		.flush_en(1'b0),
		.almost_full(writeback_fifo_almost_full),
		.enqueue_en(enqueue_writeback_request),
		.value_i(writeback_fifo_in),
		.almost_empty(),
		.empty(writeback_fifo_empty),
		.dequeue_en(writeback_complete),
		.value_o(writeback_fifo_out),
		.full()
	);
	assign writeback_address = writeback_fifo_out[544-:26];
	assign writeback_data = writeback_fifo_out[518-:512];
	sync_fifo #(
		.WIDTH(613),
		.SIZE(FIFO_SIZE),
		.ALMOST_FULL_THRESHOLD(4)
	) pending_fill_fifo(
		.clk(clk),
		.reset(reset),
		.flush_en(1'b0),
		.almost_full(fill_queue_almost_full),
		.enqueue_en(enqueue_fill_request),
		.value_i({duplicate_request, l2r_request}),
		.empty(fill_queue_empty),
		.almost_empty(),
		.dequeue_en(fill_dequeue_en),
		.value_o({l2bi_collided_miss, lmq_out_request}),
		.full()
	);
	assign l2bi_stall = fill_queue_almost_full || writeback_fifo_almost_full;
	assign m_awlen = 8'sd15;
	assign m_arlen = 8'sd15;
	assign m_bready = 1'b1;
	assign m_arsize = 3'sd2;
	assign m_awsize = m_arsize;
	assign m_awburst = 2'b01;
	assign m_arburst = 2'b01;
	assign m_wstrb = {4 {1'b1}};
	assign m_awcache = 4'b1110;
	assign m_arcache = 4'b1110;
	genvar _gv_fill_buffer_idx_1;
	generate
		for (_gv_fill_buffer_idx_1 = 0; _gv_fill_buffer_idx_1 < BURST_BEATS; _gv_fill_buffer_idx_1 = _gv_fill_buffer_idx_1 + 1) begin : mem_lane_gen
			localparam fill_buffer_idx = _gv_fill_buffer_idx_1;
			assign l2bi_data_from_memory[fill_buffer_idx * 32+:32] = fill_buffer[(BURST_BEATS - fill_buffer_idx) - 1];
		end
	endgenerate
	reg wait_axi_write_response;
	always @(*) begin
		if (_sv2v_0)
			;
		state_nxt = state_ff;
		fill_dequeue_en = 0;
		burst_offset_nxt = burst_offset_ff;
		writeback_complete = 0;
		restart_flush_request = 0;
		(* full_case, parallel_case *)
		case (state_ff)
			32'd0:
				if (writeback_pending) begin
					if (!wait_axi_write_response)
						state_nxt = 32'd1;
				end
				else if (fill_request_pending) begin
					if (l2bi_collided_miss || ((lmq_out_request[575-:64] == {defines_CACHE_LINE_BYTES {1'b1}}) && (lmq_out_request[605-:3] == 3'd2)))
						state_nxt = 32'd5;
					else
						state_nxt = 32'd3;
				end
			32'd1: begin
				burst_offset_nxt = 0;
				if (s_awready)
					state_nxt = 32'd2;
			end
			32'd2:
				if (s_wready) begin
					if (burst_offset_ff == {BURST_OFFSET_WIDTH {1'b1}}) begin
						writeback_complete = 1;
						restart_flush_request = writeback_fifo_out[6];
						state_nxt = 32'd0;
					end
					burst_offset_nxt = burst_offset_ff + 4'sd1;
				end
			32'd3: begin
				burst_offset_nxt = 0;
				if (s_arready)
					state_nxt = 32'd4;
			end
			32'd4:
				if (s_rvalid) begin
					if (burst_offset_ff == {BURST_OFFSET_WIDTH {1'b1}})
						state_nxt = 32'd5;
					burst_offset_nxt = burst_offset_ff + 4'sd1;
				end
			32'd5: begin
				state_nxt = 32'd0;
				fill_dequeue_en = 1'b1;
			end
		endcase
	end
	genvar _gv_writeback_lane_1;
	generate
		for (_gv_writeback_lane_1 = 0; _gv_writeback_lane_1 < BURST_BEATS; _gv_writeback_lane_1 = _gv_writeback_lane_1 + 1) begin : writeback_lane_gen
			localparam writeback_lane = _gv_writeback_lane_1;
			assign writeback_lanes[writeback_lane] = writeback_data[writeback_lane * 32+:32];
		end
	endgenerate
	always @(*) begin
		if (_sv2v_0)
			;
		l2bi_request = lmq_out_request;
		if (restart_flush_request) begin
			l2bi_request_valid = 1'b1;
			l2bi_request[605-:3] = 3'd4;
			l2bi_request[611-:4] = writeback_fifo_out[5-:4];
			l2bi_request[607-:2] = writeback_fifo_out[1-:2];
			l2bi_request[602] = 1'd1;
		end
		else
			l2bi_request_valid = fill_dequeue_en;
	end
	function automatic signed [3:0] sv2v_cast_4_signed;
		input reg signed [3:0] inp;
		sv2v_cast_4_signed = inp;
	endfunction
	always @(posedge clk or posedge reset) begin : update
		if (reset) begin
			state_ff <= 32'd0;
			m_arvalid <= 1'sb0;
			m_awvalid <= 1'sb0;
			m_rready <= 1'sb0;
			m_wlast <= 1'sb0;
			m_wvalid <= 1'sb0;
			burst_offset_ff <= 1'sb0;
			l2bi_perf_l2_writeback <= 1'sb0;
			wait_axi_write_response <= 1'sb0;
		end
		else begin
			state_ff <= state_nxt;
			burst_offset_ff <= burst_offset_nxt;
			if (state_ff == 32'd1)
				wait_axi_write_response <= 1;
			else if (s_bvalid)
				wait_axi_write_response <= 0;
			m_arvalid <= state_nxt == 32'd3;
			m_rready <= state_nxt == 32'd4;
			m_awvalid <= state_nxt == 32'd1;
			m_wvalid <= state_nxt == 32'd2;
			m_wlast <= ((state_nxt == 32'd2) && s_wready) && (burst_offset_ff == (sv2v_cast_4_signed(BURST_BEATS) - 2));
			l2bi_perf_l2_writeback <= enqueue_writeback_request && !writeback_fifo_almost_full;
		end
	end
	always @(posedge clk) begin
		if ((state_ff == 32'd4) && s_rvalid)
			fill_buffer[burst_offset_ff] <= s_rdata;
		m_araddr <= {l2bi_request[601-:26], {defines_CACHE_LINE_OFFSET_WIDTH {1'b0}}};
		m_awaddr <= {writeback_address, {defines_CACHE_LINE_OFFSET_WIDTH {1'b0}}};
		m_wdata <= writeback_lanes[~burst_offset_nxt];
	end
	initial _sv2v_0 = 0;
endmodule
module sync_fifo (
	clk,
	reset,
	flush_en,
	full,
	almost_full,
	enqueue_en,
	value_i,
	empty,
	almost_empty,
	dequeue_en,
	value_o
);
	parameter WIDTH = 64;
	parameter SIZE = 4;
	parameter ALMOST_FULL_THRESHOLD = SIZE;
	parameter ALMOST_EMPTY_THRESHOLD = 1;
	input clk;
	input reset;
	input flush_en;
	output wire full;
	output wire almost_full;
	input enqueue_en;
	input [WIDTH - 1:0] value_i;
	output wire empty;
	output wire almost_empty;
	input dequeue_en;
	output wire [WIDTH - 1:0] value_o;
	localparam ADDR_WIDTH = $clog2(SIZE);
	reg [ADDR_WIDTH - 1:0] head;
	reg [ADDR_WIDTH - 1:0] tail;
	reg [ADDR_WIDTH:0] count;
	reg [WIDTH - 1:0] data [0:SIZE - 1];
	function automatic signed [((ADDR_WIDTH + 0) >= 0 ? ADDR_WIDTH + 1 : 1 - (ADDR_WIDTH + 0)) - 1:0] sv2v_cast_D7FEC_signed;
		input reg signed [((ADDR_WIDTH + 0) >= 0 ? ADDR_WIDTH + 1 : 1 - (ADDR_WIDTH + 0)) - 1:0] inp;
		sv2v_cast_D7FEC_signed = inp;
	endfunction
	assign almost_full = count >= sv2v_cast_D7FEC_signed(ALMOST_FULL_THRESHOLD);
	assign almost_empty = count <= sv2v_cast_D7FEC_signed(ALMOST_EMPTY_THRESHOLD);
	assign full = count == SIZE;
	assign empty = count == 0;
	assign value_o = data[head];
	always @(posedge clk or posedge reset)
		if (reset) begin
			head <= 0;
			tail <= 0;
			count <= 0;
		end
		else if (flush_en) begin
			head <= 0;
			tail <= 0;
			count <= 0;
		end
		else begin
			if (enqueue_en) begin
				tail <= tail + 1;
				data[tail] <= value_i;
			end
			if (dequeue_en)
				head <= head + 1;
			if (enqueue_en && !dequeue_en)
				count <= count + 1;
			else if (dequeue_en && !enqueue_en)
				count <= count - 1;
		end
endmodule
module l2_cache_pending_miss_cam (
	clk,
	reset,
	request_valid,
	request_addr,
	enqueue_fill_request,
	l2r_l2_fill,
	duplicate_request
);
	parameter QUEUE_SIZE = 16;
	parameter QUEUE_ADDR_WIDTH = $clog2(QUEUE_SIZE);
	input clk;
	input reset;
	input request_valid;
	localparam defines_NUM_VECTOR_LANES = 16;
	localparam defines_CACHE_LINE_BYTES = 64;
	localparam defines_CACHE_LINE_OFFSET_WIDTH = 6;
	input wire [25:0] request_addr;
	input enqueue_fill_request;
	input l2r_l2_fill;
	output wire duplicate_request;
	wire [QUEUE_ADDR_WIDTH - 1:0] cam_hit_entry;
	wire cam_hit;
	reg [QUEUE_SIZE - 1:0] empty_entries;
	wire [QUEUE_SIZE - 1:0] next_empty_oh;
	wire [QUEUE_ADDR_WIDTH - 1:0] next_empty;
	function automatic signed [QUEUE_SIZE - 1:0] sv2v_cast_C61BA_signed;
		input reg signed [QUEUE_SIZE - 1:0] inp;
		sv2v_cast_C61BA_signed = inp;
	endfunction
	assign next_empty_oh = empty_entries & ~(empty_entries - sv2v_cast_C61BA_signed(1));
	oh_to_idx #(.NUM_SIGNALS(QUEUE_SIZE)) oh_to_idx_next_empty(
		.one_hot(next_empty_oh),
		.index(next_empty)
	);
	assign duplicate_request = cam_hit && !l2r_l2_fill;
	cam #(
		.NUM_ENTRIES(QUEUE_SIZE),
		.KEY_WIDTH(26)
	) cam_pending_miss(
		.clk(clk),
		.reset(reset),
		.lookup_key(request_addr),
		.lookup_idx(cam_hit_entry),
		.lookup_hit(cam_hit),
		.update_en(request_valid && (cam_hit ? l2r_l2_fill : enqueue_fill_request)),
		.update_key(request_addr),
		.update_idx((cam_hit ? cam_hit_entry : next_empty)),
		.update_valid((cam_hit ? !l2r_l2_fill : enqueue_fill_request))
	);
	always @(posedge clk or posedge reset)
		if (reset)
			empty_entries <= {QUEUE_SIZE {1'b1}};
		else if (cam_hit & l2r_l2_fill)
			empty_entries[cam_hit_entry] <= 1'b1;
		else if (!cam_hit && enqueue_fill_request)
			empty_entries[next_empty] <= 1'b0;
endmodule
module cam (
	clk,
	reset,
	lookup_key,
	lookup_idx,
	lookup_hit,
	update_en,
	update_key,
	update_idx,
	update_valid
);
	parameter NUM_ENTRIES = 2;
	parameter KEY_WIDTH = 32;
	parameter INDEX_WIDTH = $clog2(NUM_ENTRIES);
	input clk;
	input reset;
	input [KEY_WIDTH - 1:0] lookup_key;
	output wire [INDEX_WIDTH - 1:0] lookup_idx;
	output wire lookup_hit;
	input update_en;
	input [KEY_WIDTH - 1:0] update_key;
	input [INDEX_WIDTH - 1:0] update_idx;
	input update_valid;
	reg [KEY_WIDTH - 1:0] lookup_table [0:NUM_ENTRIES - 1];
	reg [NUM_ENTRIES - 1:0] entry_valid;
	wire [NUM_ENTRIES - 1:0] hit_oh;
	genvar _gv_test_index_1;
	generate
		for (_gv_test_index_1 = 0; _gv_test_index_1 < NUM_ENTRIES; _gv_test_index_1 = _gv_test_index_1 + 1) begin : lookup_gen
			localparam test_index = _gv_test_index_1;
			assign hit_oh[test_index] = entry_valid[test_index] && (lookup_table[test_index] == lookup_key);
		end
	endgenerate
	assign lookup_hit = |hit_oh;
	oh_to_idx #(.NUM_SIGNALS(NUM_ENTRIES)) oh_to_idx_hit(
		.one_hot(hit_oh),
		.index(lookup_idx)
	);
	always @(posedge clk or posedge reset)
		if (reset) begin : sv2v_autoblock_1
			reg signed [31:0] i;
			for (i = 0; i < NUM_ENTRIES; i = i + 1)
				entry_valid[i] <= 1'b0;
		end
		else if (update_en)
			entry_valid[update_idx] <= update_valid;
	always @(posedge clk)
		if (update_en)
			lookup_table[update_idx] <= update_key;
endmodule
module oh_to_idx (
	one_hot,
	index
);
	reg _sv2v_0;
	parameter NUM_SIGNALS = 4;
	parameter DIRECTION = "LSB0";
	parameter INDEX_WIDTH = $clog2(NUM_SIGNALS);
	input [NUM_SIGNALS - 1:0] one_hot;
	output reg [INDEX_WIDTH - 1:0] index;
	always @(*) begin : convert
		if (_sv2v_0)
			;
		index = 0;
		begin : sv2v_autoblock_1
			reg signed [31:0] oh_index;
			for (oh_index = 0; oh_index < NUM_SIGNALS; oh_index = oh_index + 1)
				if (one_hot[oh_index]) begin
					if (DIRECTION == "LSB0")
						index = index | oh_index[INDEX_WIDTH - 1:0];
					else
						index = index | ~oh_index[INDEX_WIDTH - 1:0];
				end
		end
	end
	initial _sv2v_0 = 0;
endmodule
