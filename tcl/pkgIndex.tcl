# Preserve exact package requests while reading the product release from VERSION.
apply {{dir} {
    set f [open [file join $dir .. VERSION] r]
    try {set version [string trim [read $f]]} finally {close $f}
    foreach requested [list $version 1.4.0 1.3.0 1.2.0 1.1.0 1.0.0 90.0] {
        package ifneeded leansynth $requested [list apply {{file requested} {
            namespace eval ::leansynth {}
            set ::leansynth::_requested $requested
            try {source $file} finally {unset ::leansynth::_requested}
        }} [file join $dir leansynth.tcl] $requested]
    }
}} $dir
