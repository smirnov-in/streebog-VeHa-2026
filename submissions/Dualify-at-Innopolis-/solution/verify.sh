#!/usr/bin/env bash
# Verify task1 solution from repository root (clean build in /tmp; repo may be ro).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SOLUTION="$SCRIPT_DIR"
OFFICIAL_STREEBOG="$SCRIPT_DIR/../official/VeHa-2026-pack/Streebog.v"

log() { printf '%s\n' "$*" >&2; }
die() { log "error: $*"; exit 1; }

[[ -f "$SOLUTION/Streebog.v" ]] || die "missing $SOLUTION/Streebog.v"
[[ -f "$OFFICIAL_STREEBOG" ]] || die "missing official Streebog.v at $OFFICIAL_STREEBOG"

if ! cmp -s "$OFFICIAL_STREEBOG" "$SOLUTION/Streebog.v"; then
  log "Streebog.v does not match $OFFICIAL_STREEBOG"
  diff -u "$OFFICIAL_STREEBOG" "$SOLUTION/Streebog.v" >&2 || true
  exit 1
fi

# Top-level solution *.v only (not tutorial/ etc.).
shopt -s nullglob
v_files=("$SOLUTION"/*.v)
[[ ${#v_files[@]} -gt 0 ]] || die "no .v files in $SOLUTION"

if grep -nEw 'Admitted|admit|Abort|Axioms?' "${v_files[@]}"; then
  die "unfinished proof or explicit axiom in solution"
else
  [[ $? -eq 1 ]] || die "could not scan solution sources"
fi

BUILD_DIR="$(mktemp -d /tmp/task1-verify.XXXXXX)"
ASSUME_LOG="${BUILD_DIR}/assumptions.log"
cleanup() { rm -rf "$BUILD_DIR"; }
trap cleanup EXIT

cp "$SOLUTION"/Makefile "$SOLUTION"/*.v "$BUILD_DIR"/
if [[ -f "$SOLUTION/_RocqProject" ]]; then
  cp "$SOLUTION/_RocqProject" "$BUILD_DIR"/
fi

(
  cd "$BUILD_DIR"
  make check

  theorems=(g_collision H512_collision_res H512_equiv block_decomposition
            fuel_sufficient checksum_correct counter_correct pad_length
            padding_roundtrip padding_injective)
  {
    printf 'Require Import Task Spec Padding.\n'
    printf 'Print Assumptions %s.\n' "${theorems[@]}"
  } > CheckAssumptions.v

  if ! rocq compile CheckAssumptions.v >"$ASSUME_LOG" 2>&1; then
    log "failed to compile CheckAssumptions.v"
    cat "$ASSUME_LOG" >&2
    exit 1
  fi

  closed=$(grep -cF 'Closed under the global context' "$ASSUME_LOG" || true)
  if [[ "$closed" -ne "${#theorems[@]}" ]]; then
    log "Print Assumptions: expected ${#theorems[@]} closed theorems, got $closed"
    cat "$ASSUME_LOG" >&2
    exit 1
  fi
  if grep -Eiq 'depends on axioms|Axioms:' "$ASSUME_LOG"; then
    log "Print Assumptions reported open axioms"
    cat "$ASSUME_LOG" >&2
    exit 1
  fi

  log "Closed under the global context: ${theorems[*]}"
  log "Checking compiled proofs with rocqchk"
  rocqchk -silent Task Spec Padding TestHash Boundary
)

log "task1 verify: ok"