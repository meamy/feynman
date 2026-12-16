#!/bin/bash
#
# Exports benchmark circuits to pytket-dqc in two versions:
#   1. feynopt -purecircuit                        -> circuits/qc                (default)
#                                                     circuits/qasm_cnotdihedral (cnotdihedral)
#   2. feynopt -purecircuit -inline -O2 -cnotmin   -> circuits/graysynth_qasm                (default)
#                                                     circuits/graysynth_qasm_cnotdihedral (cnotdihedral)
#
# Usage (from the feynman project root):
#   ./export_circuit.sh                 # circuits listed in CIRCUITS below, from benchmarks/qasm
#   ./export_circuit.sh cnotdihedral    # every .qasm file in benchmarks/qasm_cnotdihedral

set -eu

# Same list as run_dqc.sh (default suite)
CIRCUITS_LIST=(
    adder_8
    barenco_tof_3
    barenco_tof_4
    barenco_tof_5
    barenco_tof_10
    csla_mux_3
    csum_mux_9
    # cycle_17_3
    # fprenorm
    "gf2^4_mult"
    "gf2^5_mult"
    "gf2^6_mult"
    "gf2^7_mult"
    "gf2^8_mult"
    "gf2^9_mult"
    "gf2^10_mult"
    "gf2^16_mult"
    grover_5
    ham15-high
    ham15-low
    ham15-med
    hwb6
    # hwb8
    # hwb10
    # hwb12
    mod_adder_1024
    # "mod_adder_1048576"
    mod_mult_55
    mod_red_21
    mod5_4
    qcla_adder_10
    qcla_com_7
    qcla_mod_7
    # qft_4
    rc_adder_6
    tof_3
    tof_4
    tof_5
    tof_10
    vbe_adder_3
)

FEYNMAN_DIR="/Users/duykhangnguyentruong/Development/feynman"
PYTKET_DQC_DIR="/Users/duykhangnguyentruong/Development/pytket-dqc"
CIRCUITS_BASE="${PYTKET_DQC_DIR}/examples/benchmarks/circuits"

# -purecircuit: treat every qubit as an input (unknown initial state). Without it,
# feynopt optimises QASM as if all qubits start in |0>, which collapses a
# CNOT-dihedral circuit to a few X gates.
PURE_FLAGS=(-purecircuit)
FEYNOPT_FLAGS=(-purecircuit -inline -cnotmin -simplify)

OK="✅"
BAD="❌"

# --- Which benchmark set to export ---
SUITE="${1:-default}"
case "$SUITE" in
    default)
        SRC_DIR="${FEYNMAN_DIR}/benchmarks/qasm"
        COPY_DIR="${CIRCUITS_BASE}/qc"
        SYNTH_DIR="${CIRCUITS_BASE}/graysynth_qasm"
        ;;
    cnotdihedral)
        SRC_DIR="${FEYNMAN_DIR}/benchmarks/qasm_cnotdihedral"
        COPY_DIR="${CIRCUITS_BASE}/qasm_cnotdihedral"
        SYNTH_DIR="${CIRCUITS_BASE}/graysynth_qasm_cnotdihedral"
        ;;
    *)
        echo "Unknown suite: $SUITE (use: cnotdihedral, or no argument)"
        exit 1
        ;;
esac

cd "$FEYNMAN_DIR"

# --- Checks ---
if [ ! -d "${PYTKET_DQC_DIR}/examples/benchmarks" ]; then
    echo "${BAD} pytket-dqc benchmarks folder not found: ${PYTKET_DQC_DIR}/examples/benchmarks"
    exit 1
fi
if [ ! -d "$SRC_DIR" ]; then
    echo "${BAD} Source folder not found: ${SRC_DIR}"
    exit 1
fi

# --- Build the list of input files ---
CIRCUITS=()
MISSING=()
if [ "$SUITE" = "cnotdihedral" ]; then
    # Every circuit in the folder (zero-padded names keep them in order)
    shopt -s nullglob
    CIRCUITS=("$SRC_DIR"/*.qasm)
    shopt -u nullglob
    if [ "${#CIRCUITS[@]}" -eq 0 ]; then
        echo "${BAD} No .qasm files in ${SRC_DIR} (run: cabal run gen-cnotdihedral)"
        exit 1
    fi
else
    # The circuits listed in CIRCUITS_LIST; missing files are reported, not fatal
    for NAME in "${CIRCUITS_LIST[@]}"; do
        if [ -f "${SRC_DIR}/${NAME}.qasm" ]; then
            CIRCUITS+=("${SRC_DIR}/${NAME}.qasm")
        else
            MISSING+=("${NAME}.qasm")
        fi
    done
    if [ "${#CIRCUITS[@]}" -eq 0 ]; then
        echo "${BAD} None of the listed circuits were found in ${SRC_DIR}"
        exit 1
    fi
fi

# --- Build once; call the binary directly (same as 'cabal run feynopt --', without the per-call overhead) ---
echo "Building..."
cabal build -v0 feynopt
FEYNOPT="$(cabal list-bin feynopt)"
echo "Suite:  ${SUITE}"
echo "Input:  ${SRC_DIR}"
echo ""

mkdir -p "$COPY_DIR" "$SYNTH_DIR"

# Remove old .qasm files so circuits from earlier runs don't linger
rm -f "$COPY_DIR"/*.qasm "$SYNTH_DIR"/*.qasm

TOTAL=${#CIRCUITS[@]}
PURE_FAILED=()
FAILED=()

# Run feynopt with the given flags on every circuit, writing results to OUT_DIR.
# Failures are appended to the array named by FAILED_VAR.
#   usage: run_feynopt OUT_DIR FAILED_VAR FLAG...
run_feynopt() {
    local OUT_DIR="$1" FAILED_VAR="$2"
    shift 2
    local INDEX=0 SRC NAME OUT RC
    for SRC in "${CIRCUITS[@]}"; do
        INDEX=$((INDEX + 1))
        NAME="$(basename "$SRC")"
        OUT="${OUT_DIR}/${NAME}"

        RC=0
        "$FEYNOPT" "$@" "$SRC" > "$OUT" 2> "${OUT}.err" || RC=$?

        if [ "$RC" -eq 0 ] && [ -s "$OUT" ]; then
            printf "[%d/%d] %s %s\n" "$INDEX" "$TOTAL" "$OK" "$NAME"
            rm -f "${OUT}.err"
        else
            printf "[%d/%d] %s %s (exit %d, see %s)\n" "$INDEX" "$TOTAL" "$BAD" "$NAME" "$RC" "${OUT}.err"
            rm -f "$OUT"
            eval "${FAILED_VAR}+=(\"\$NAME\")"
        fi
    done
}

# Print "<label>: ok/total" and list any failures.
#   usage: report LABEL NAME...
report() {
    local LABEL="$1"
    shift
    printf "%s: %d/%d\n" "$LABEL" "$((TOTAL - $#))" "$TOTAL"
    if [ "$#" -gt 0 ]; then
        echo "Failed:"
        local F
        for F in "$@"; do
            echo "   ${BAD} ${F}"
        done
    fi
}

# --- Job 1: pure circuits (feynopt -purecircuit only) ---
echo "Job 1: feynopt ${PURE_FLAGS[*]}"
run_feynopt "$COPY_DIR" PURE_FAILED "${PURE_FLAGS[@]}"
echo ""

# --- Job 2: optimise each circuit ---
echo "Job 2: feynopt ${FEYNOPT_FLAGS[*]}"
run_feynopt "$SYNTH_DIR" FAILED "${FEYNOPT_FLAGS[@]}"

# --- Summary ---
echo ""
echo "────────────────────────────────────────"
report "Pure     " ${PURE_FAILED[@]+"${PURE_FAILED[@]}"}
report "Optimised" ${FAILED[@]+"${FAILED[@]}"}
if [ "${#MISSING[@]}" -gt 0 ]; then
    echo "Not found in ${SRC_DIR} (skipped):"
    for F in "${MISSING[@]}"; do
        echo "   ${BAD} ${F}"
    done
fi
echo "Originals: ${COPY_DIR}"
echo "Optimised: ${SYNTH_DIR}"
echo "────────────────────────────────────────"