# State cells and SRAM binding

LeanSynth maps the combinational logic between state boundaries, selects compatible Liberty state cells and instantiates SRAMs from explicit port contracts. The exported Verilog contains the top-level wrapper and a separate mapped combinational module. The wrapper can include synthesizable adapter logic.

**Timing covers the combinational boundaries only.** A project reports boundary feasibility separately from full timing closure. Read [what the checks establish](#what-the-checks-establish) before interpreting the area and timing numbers.

## Run the examples

Start at the package root. Use the prebuilt distribution or build the mapper and Lean RTL frontend with `make generic` and `make lean`. The examples select the included SKY130 HD Liberty views. To use another [technology](technology.md), append `--technology cells.toml` with the appropriate views. For split libraries, include both the combinational and sequential parts in each corner.

```sh
./leansynth synth examples/state/pipeline.json --period 16 -o build/pipeline
./leansynth synth examples/state/scratchpad.json --period 16 \
    --macro examples/state/demo_macro.json -o build/wide
./leansynth synth examples/state/scratchpad.json --period 16 \
    --macro examples/state/demo_banked_macro.json -o build/banked
./leansynth --json sta build/banked
./leansynth --json verify build/banked
```

The [pipeline](../examples/state/pipeline.json) has a four-bit register with an active-low asynchronous reset, an active-high enable and a feedback expression. The [scratchpad](../examples/state/scratchpad.json) has eight rows of eight bits. Its output holds the previous read value on writes. The two synthetic macro contracts illustrate how the same logical memory can be implemented in different geometries.

| Macro contract | Width lanes | Depth banks | Physical instances | Bank-select bits | Declared macro area |
| --- | ---: | ---: | ---: | ---: | ---: |
| [8 × 4](../examples/state/demo_macro.json) | 2 | 1 | 2 | 0 | 25.0 |
| [4 × 4](../examples/state/demo_banked_macro.json) | 2 | 2 | 4 | 1 | 28.0 |

The areas are illustrative inputs. To simulate or implement the netlist, supply functional models or physical views matching the instantiated cells and macros. A contract describes a macro's interface and behavior. It does not implement an SRAM.

## Specify the design

Use one preprocessed ANSI-style module with `--top`, or a structural JSON design with its own `top`. State inference recognizes a restricted grammar. Use a single nonblocking assignment for each register, optionally guarded by reset and enable. For example, the following module has the same state behavior as the pipeline above.

```systemverilog
module pipeline(input logic clk, rst_n, enable,
                input logic [3:0] x, y, output logic [3:0] q);
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) q <= 4'b0000;
    else if (enable) q <= (x & y) ^ q;
  end
endmodule
```

An edge in the sensitivity list must agree with the corresponding asynchronous reset condition. Omitting the reset edge makes the reset synchronous. A transparent latch uses `always_latch if (gate) q <= d;`. The simple synchronous RAM form uses a single address for write and read. In `if (we) mem[a] <= d; else q <= mem[a];` the output holds during writes. With an unconditional `q <= mem[a];` after the conditional write, the read observes the old word.

Use JSON for explicit port semantics, multiple memory ports, masked writes and integrated clock gates. The top-level `inputs`, `outputs` and optional `wires` map signal names to positive bit widths. Each entry of `states` or `memories` drives a declared signal. Use `assigns` for other combinational drivers. Keep names beginning with `ls_boundary_` free for generated wiring. A preprocessor, arbitrary procedural RTL, hierarchical memory inference and incomplete control specifications are outside this frontend's scope.

### Register and latch semantics

| Field in a `states` entry | Meaning |
| --- | --- |
| `kind` | `ff` by default, `latch` for a transparent latch, or `clock_gate` |
| `clock`, `clock_positive` | Rising or falling active edge for a flip-flop, high or low transparent level for a latch |
| `d`, `q` | Data expression and output name. The width of `q` determines the number of one-bit cells |
| `enable`, `enable_positive` | Optional update enable. A disabled element holds its current value |
| `reset`, `reset_positive`, `reset_async`, `reset_value` | Optional reset. Default behavior is asynchronous reset to zero. An integer reset word must fit the output width |
| `clear`, `preset` | Alternative asynchronous controls with individual `clear_positive` and `preset_positive` flags. When both are present, `conflict` must specify the simultaneous value, 0 or 1 |
| `scan`, `test` | Optional single-bit scan data and active-high scan select. Supply both for a scan register |

Polarity flags default to `true`. A synchronous reset takes precedence over scan and enable. A `clock_gate` takes a clock, enable, optional active-high test input and one gated output `q`. The mapper requires compatible integrated clock gating semantics. It checks the gate's transparent phase, control truth table and output function before selecting it.

The state reader recognizes scalar Liberty `ff` and `latch` groups. It compares full next-state truth tables, including complemented data, complemented outputs, hold feedback and scan selection. It uses a common signature across all supplied corners. A mismatched asynchronous control, unrepresentable simultaneous preset/clear value or missing latch produces a binding error. State banks and arbitrary state tables are outside this subset.

The mapper can reverse the state encoding, exchange clear and preset roles, invert controls or introduce a feedback multiplexer. Unused physical controls are tied inactive. It prefers implementations with fewer residual expressions, then fewer adapters and lower area. A missing mux can be decomposed into available gates. If primitive adapter cells are unavailable, synthesizable expressions may remain in the wrapper. Check `state_summary.residual_adapters` and review clock polarity changes before clock-tree design.

## Describe an SRAM

Repeat `--macro FILE` for multiple candidates. In a technology or project TOML file, set `macros = ["ram.json"]` under `[technology]`. Paths resolve relative to the containing file. A JSON catalog may be a single macro, an array, or an object with a `macros` array. Each macro must have a distinct name.

A physical contract adds `name` and `area_um2` to the logical memory fields. Physical port values are pin names. In the design's `memories` array they are connected signal names. This example is the 4 × 4 macro used in the depth-banked run.

```json
{
  "name": "DemoRam4x4",
  "depth": 4,
  "width": 4,
  "area_um2": 7.0,
  "latency": 1,
  "collision": "hold",
  "bit_order": "lsb0",
  "ports": [{
    "kind": "rw",
    "clock": "CK",
    "enable": "CEN",
    "enable_positive": false,
    "write": "WEN",
    "write_positive": false,
    "addr": "A",
    "din": "D",
    "dout": "Q"
  }]
}
```

- `depth` counts words and `width` counts data bits per word. The address width is `max(1, ceil(log2(depth)))`. The contract covers valid word addresses only.
- `latency` counts read cycles. Use 0 for an asynchronous read and 1 for a synchronous read. Larger latencies require an identical macro latency and a single depth bank.
- `collision` specifies read behavior on a simultaneous write to the same word. Use `old`, `new`, `hold` or `undefined`. The value applies to a read/write port during a write and to cross-port read/write conflicts. The contract must describe the actual behavior, including masked writes. Two macros of identical dimensions may differ here.
- `disabled` specifies read behavior with the port disabled. Synchronous reads default to `hold` and asynchronous reads require `undefined`.
- `bit_order` and `addr_order` default to `lsb0`. Under `msb0`, index zero is the most significant bit. Data and write-mask ordering follow `bit_order`. Address significance is independent.
- A port's `kind` is `r`, `w` or `rw`. Each port needs `addr`. Reads require `dout`, writes require `din`, and a shared `rw` port requires a `write` control. Writes and synchronous reads require `clock`. The optional `enable` controls the entire port. Specify `clock_positive`, `enable_positive` or `write_positive` to change a polarity.
- A write port may have `mask` and `mask_granularity`. The latter gives data bits per mask bit and must divide the word width. An active mask bit permits writing the group. Use `mask_positive = false` for an active-low mask. A finer physical mask can repeat each logical mask bit. Coarser masks that cannot preserve independent writes are rejected.

The reader can also use a complete Liberty `memory` group with `type: ram`, `address_width` and `word_width`, typed buses, and `memory_read` and `memory_write` groups on the data terminals. This form needs explicit `latency`, `collision` and `bit_order` metadata as extensions. Port groups supply `address`, `clocked_on` and any necessary `enable`, `write` or `mask` roles. An optional `port` label distinguishes accesses that share an address bus. Use the JSON contract when vendor Liberty omits these details. No pin role or collision behavior is inferred from the macro name.

### How tiling preserves the interface

A binding uses one macro type and a one-to-one assignment of logical to physical ports. Among compatible plans the mapper minimizes total declared macro area, then instance count and bank count. It checks shared physical pins for conflicting connections. It preserves writer order and never merges independently addressed logical ports.

Width lanes cover contiguous logical bits. A partially used lane receives zero padding on unused input bits, and its unused outputs are discarded. For a physical depth `D`, the bank for word `a` is `floor(a / D)` and the local row is `a mod D`. This applies to non-power-of-two depths too. Every physical port needs chip enable when banking by depth.

Synchronous reads register the bank selection alongside the read. A disabled read holds its selection. For `hold` on a shared port, a write preserves the previous bank selection. Both `old` and `new` select the bank addressed by the write. Asynchronous reads use the current address. The mapper rejects depth banking for pipelined reads beyond one cycle, multiport hold collisions and hold behavior that a disabled bank cannot preserve. Designs requiring unrelated collision rules per port, ambiguous shared controls, mixed macro types within one logical memory or unsupported access counts require a different contract or explicit wrapper.

## What the checks establish

- The binder exhaustively checks the local two-state transition relation for an implemented state shape. SRAM validation checks the contract, instance coverage, port assignment, mask boundaries and generated wiring. These checks rely on truthful Liberty and macro metadata.
- `verify` checks boundary NAND equivalence and the integrity of the bound wrapper. A pass has `sequential_equivalence = false`. Full sequential equivalence, power-up behavior, metastability and the internal implementation of an SRAM require independent validation.
- `sta` times the mapped combinational boundary. It excludes clock-to-Q, sequential setup and hold arcs, SRAM access timing, clock trees and wrapper glue. Check `boundary_constraints_met` and `timing_scope`. If `timing_applicable` is false, there are no active combinational endpoints. Ignore stored delay and slack fields in that case. With `full_timing_checked = false`, the project keeps `meets_constraints` false, so `--require-timing` cannot certify this design.
- Reported area adds mapped combinational cells, bound state cells, mapped adapters and declared SRAM area. Use consistent area units across libraries and contracts. Unmapped expressions, SRAM decode logic, output muxes and bank-select registers contribute no characterized area here. Review `state_summary.selector_register_bits`, `reports/binding.json` and `netlist/mapped.v` before using this estimate.

The [technology guide](technology.md) describes library selection and replay. The binding manifest records the wrapper, selected cells and macro file hashes so that replay can detect changed bindings.

For inferred RTL the wrapper preserves declaration order, including interleaved input and output ports. A structured design can supply an explicit `port_order` array. With no combinational outputs the boundary submodule drives only an unused constant. The report marks `state_summary.no_combinational_outputs` and the zero combinational delay carries no information about the SRAM access time.
