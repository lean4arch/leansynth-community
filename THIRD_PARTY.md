# Third-party material

## Bundled technology data

The three text Liberty files in `src/nldm/` are **modified timing views** of the SkyWater SKY130 high-density standard-cell library. Each file carries a modification notice. Keep this document, the notices and the license copies when redistributing these files.

| Component | Source revision | License copy |
| --- | --- | --- |
| SkyWater `sky130_fd_sc_hd` | [ac7fb61f](https://github.com/google/skywater-pdk-libs-sky130_fd_sc_hd/tree/ac7fb61f06e6470b94e8afdf7c25268f62fbd7b1) | [Apache-2.0](LICENSES/SKY130_HD_APACHE_2_0.txt) |
| SkyWater Liberty serializer used upstream | [7198cf64](https://github.com/google/skywater-pdk/blob/7198cf647113f56041e02abf3eb623692820c5e1/scripts/python-skywater-pdk/skywater_pdk/liberty.py) | [Apache-2.0](LICENSES/SKYWATER_GENERATOR_APACHE_2_0.txt) |

The serializer's basic Liberty output was filtered to omit leakage and internal power, first and last CCS noise stages, and power/ground pin groups. Filtering preserves the order of cells and remaining tables. The supplied timing views omit information needed for power or power-integrity studies. They are not a complete PDK. The source FF corner is named `ff_n40C_1v95_ccsnoise`.

| View | Operating point | File |
| --- | --- | --- |
| Typical | 25 °C, 1.80 V | [TT](src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib) |
| Slow | 100 °C, 1.60 V | [SS](src/nldm/sky130_fd_sc_hd__ss_100C_1v60.lib) |
| Fast | −40 °C, 1.95 V | [FF](src/nldm/sky130_fd_sc_hd__ff_n40C_1v95.lib) |

## External dependencies

Install Python, NumPy, GNU Make, Bash, Tcl and a C++17 GNU toolchain separately. The optional Lean frontend uses Lean and mathlib with transitive package revisions in [lake-manifest.json](lean/lake-manifest.json). Their source trees, toolchains and binaries are excluded from this distribution. Each dependency retains its own licensing terms.

Benchmark RTL, proprietary tools, vendor SRAM models and experiment-specific weights are excluded. The examples are small original logic circuits.
