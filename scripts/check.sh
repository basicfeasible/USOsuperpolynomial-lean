#!/bin/sh
# Local reviewer checks. Run after `lake exe cache get`.
set -eu
cd "$(dirname "$0")/.."
check_log=$(mktemp "${TMPDIR:-/tmp}/superpolyuso-check.XXXXXX")
trap 'rm -f "$check_log"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

run_check() {
  check_label=$1
  shift
  printf '%s ... ' "$check_label"
  if "$@" >"$check_log" 2>&1; then
    printf 'passed\n'
  else
    check_status=$?
    printf 'FAILED\n' >&2
    cat "$check_log" >&2
    exit "$check_status"
  fi
}

no_sorry() {
  if grep -rn --include='*.lean' -w 'sorry' USOsuperpolynomial USOsuperpolynomial.lean; then
    return 1
  fi
}

run_check '[1/5] Library build' lake build
run_check '[2/5] No sorry in the sources' no_sorry
run_check '[3/5] Project axiom audit' lake env lean scripts/CheckAxioms.lean
run_check '[4/5] Paper path and statement boundary' lake env lean scripts/CheckPaperPath.lean
run_check '[5/5] Figure 1 and query-convention examples' lake env lean scripts/CheckExamples.lean
