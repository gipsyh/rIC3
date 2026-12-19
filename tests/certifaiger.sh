#!/usr/bin/env bash
# Run these commands from the rIC3 repository root.
#
# Clone Certifaiger with macOS support if ../certifaiger does not exist:
#   git clone -b ric3 https://github.com/gipsyh/certifaiger.git ../certifaiger
#
# Build the checker and the test framework:
#   cargo build --bin ric3
#   make -C ../certifaiger
#
# Check one model:
#   ../certifaiger/bin/certified "$PWD/tests/certifaiger.sh" ../certifaiger/tests/01_model.aag
# Generate and check one random model (seed 1):
#   ../certifaiger/bin/random "$PWD/tests/certifaiger.sh" 1
# Fuzz continuously with one worker (Ctrl-C to stop):
#   ../certifaiger/bin/certifuzzer "$PWD/tests/certifaiger.sh" 1

set -euo pipefail

# Configuration
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
RIC3_BIN="$root/target/debug/ric3"
RIC3_ARGS=(ic3)

# certifuzzer probes for tunable options before launching workers.
if [[ ${1:-} == --range ]]; then
    exit 0
fi
if (( $# < 3 )); then
    echo "Usage: $0 MODEL SAT_WITNESS UNSAT_WITNESS [ENGINE_OPTIONS...]" >&2
    exit 2
fi

model=$1
sat=$2
unsat=$3
shift 3

# ric3 writes both kinds of witness via --cert. Route it after solving.
witness=$(mktemp "${TMPDIR:-/tmp}/ric3-witness.XXXXXXXX")
trap 'rm -f -- "$witness"' EXIT
result=$(RUST_LOG=error "$RIC3_BIN" check "$model" --ui false --cert "$witness" "${RIC3_ARGS[@]}" "$@" |
    awk -F'[ (]' '/^P0: (UNSAT|SAT\([0-9]+\)|UNKNOWN(\([0-9]+\))?)$/ { print $2; next } { print > "/dev/stderr" }')
if [[ ! -s "$witness" ]]; then
    echo "ric3 produced no witness for $model ($result)" >&2
    exit 1
fi

case "$result" in
    SAT)   mv -- "$witness" "$sat"; echo sat ;;
    UNSAT) mv -- "$witness" "$unsat"; echo unsat ;;
    *) echo "Unexpected ric3 result: $result" >&2; exit 1 ;;
esac
