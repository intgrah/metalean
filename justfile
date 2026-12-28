filter_bin := "scripts/filter/target/release/filter"

default:
    @just --list

build:
    lake build metalean

build-filter:
    cargo build --release --manifest-path scripts/filter/Cargo.toml

unsafefast file:
    .lake/build/bin/metalean unsafefast {{ file }}

safe file:
    .lake/build/bin/metalean safe {{ file }}

trace file:
    .lake/build/bin/metalean unsafefast --verbose {{ file }}

filter input output:
    {{ filter_bin }} {{ input }} {{ output }}
