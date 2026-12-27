# Run from the project root with tclsh examples/api/run.tcl.
lappend auto_path [file normalize tcl]
package require leansynth 1.8.0

set out build/api-tcl
try {
    set summary [::leansynth::synth examples/xor/nand.txt \
        --output $out --period 16 --steps 32 --require-timing]
    ::leansynth::verify $out
} trap {LEANSYNTH EXIT} {message details} {
    puts stderr $message
    exit [lindex [dict get $details -errorcode] 2]
}
puts [format "%.4f um^2   %.6f ns" \
    [dict get $summary area_um2] [dict get $summary worst_ns]]
puts [dict get $summary output_sha256]
