#!/usr/bin/env bash

set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "${script_dir}/.." && pwd)"
cd "${repo_root}"

configure_lean_toolchain() {
  # shellcheck source=lean-toolchain-env.sh
  source "${script_dir}/lean-toolchain-env.sh"
  logos_configure_lean_toolchain
}

# Run every example in a directory through a checker executable, requiring its
# final nonempty output line and its exit status to match what is expected.
run_examples() {
  local exe="$1" dir="$2" pattern="$3" expected="$4"

  shopt -s nullglob
  local examples=("${dir}"/${pattern})

  if [ "${#examples[@]}" -eq 0 ]; then
    echo "No examples found under ${dir}/." >&2
    exit 1
  fi

  echo "Running ${#examples[@]} examples from ${dir} through ${exe}..."
  local example output result status want want_status
  for example in "${examples[@]}"; do
    echo "::group::${example}"

    want="${expected}"
    want_status=0

    set +e
    output="$(lake exe "${exe}" "${example}" 2>&1)"
    status=$?
    set -e

    printf '%s\n' "${output}"
    if [ "${status}" -ne "${want_status}" ]; then
      echo "Expected ${example} to exit with status ${want_status}, got ${status}" >&2
      exit 1
    fi
    result="$(printf '%s\n' "${output}" | awk 'NF { line = $0 } END { print line }')"
    if [ "${result}" != "${want}" ]; then
      echo "Expected ${example} to report ${want}, got: ${result}" >&2
      exit 1
    fi
    echo "::endgroup::"
  done
}

run_proof_hygiene() {
  echo "Checking Cpc and CpcMini for proof escape hatches..."
  bash scripts/check-proof-hygiene.sh
}

# Modularity invariants of the checker layer: that the two packages share one
# Checker.lean, that it names no rule and no operator, and that the layer
# depends on `and` alone. Textual, so it needs no toolchain and no build.
#
# The rule layer's one structural invariant rides along here, for the same
# reason: a rule file importing another rule file makes the two a unit, and
# check-rule-style.sh is textual and just as cheap. So is
# check-proof-performance.py, which keeps out the proof patterns that made
# single commands take tens of seconds.
run_proof_modularity() {
  bash scripts/check-proof-modularity.sh
  python3 scripts/check-checker-boundary.py
  echo
  bash scripts/check-rule-style.sh
  echo
  python3 scripts/check-proof-performance.py
}

# The generated packages against the signature they came from, which this
# repository keeps a copy of. Needs the Eunoia compiler and nothing from cvc5;
# pass "skip" to pass silently where the compiler has not been set up, which is
# what running every group locally wants.
run_regeneration() {
  echo "Checking the synchronization scripts..."
  python3 -B -m unittest discover -s test/install -v

  if [ ! -f install/deps/eoc-env.sh ]; then
    if [ "${1:-}" = "skip" ]; then
      echo "Skipping the regeneration check: install/deps/eoc-env.sh is not"
      echo "there, so the Eunoia compiler has not been set up. Run"
      echo "install/get-eo-compiler.sh once to include this check."
      return 0
    fi
    echo "The Eunoia compiler has not been set up: install/deps/eoc-env.sh" >&2
    echo "is not there. Run install/get-eo-compiler.sh first." >&2
    exit 1
  fi

  echo "Checking that Cpc and CpcMini are what install/defs/Cpc.cached.eo compiles to..."
  if bash install/install-cpc.sh --all --cached --check; then
    return 0
  fi
  cat >&2 <<MSG

A generated package is not what install/defs/Cpc.cached.eo compiles to, so it no
longer follows the signature it comes from. Either it was edited by hand where
it is generated, or it was regenerated from a signature that was never
recorded.

Regenerate both packages from the cached signature with

  install/install-cpc.sh --all --cached

or, if the signature has moved on and the packages should follow it, compile
that one instead, which records it as it goes:

  install/install-cpc.sh --all <cvc5>/proofs/eo/cpc/Cpc.eo
MSG
  exit 1
}

run_regressions() {
  echo "Checking the generated parser tables against the signature..."
  python3 scripts/check-parser-tables.py

  echo "Checking parser tests..."
  lake build Logos.Parser Cpc.Parser Cpc.SmtTranslate
  lake env lean test/Parser.lean
  lake env lean test/CpcParser.lean

  echo "Checking checker diagnostics..."
  lake build Cpc.Diagnostics
  lake env lean test/CheckerDiagnostics.lean

  echo "Building the CPC executables..."
  lake build logos logos-native

  echo "Checking the Lean-native API..."
  lake env lean test/NativeApi.lean

  # Proofs in the Lean term syntax, checked by logos-native.
  run_examples logos-native test/regress '*.cpc.lean' true
  # The same proofs in s-expression syntax, checked by logos (Cpc.Parser).
  run_examples logos test/regress/sexp '*.cpc' correct
}

# The whole proof of CPC: every rule, then Cpc.Proofs.Checker, Cpc.ApiCorrect and
# the rest of the verification library. Cold, this is about 80 minutes on a CI
# runner (four cores, 2026-12-06). Lake runs a Lean process a core, or
# CPC_PROOFS_JOBS (6 in CI, set in .github/workflows/cpc-proofs.yml). Lake
# keeps what it built, so a second run rebuilds only what changed. Once the
# build is over, this fails if a Lean command used more than 2*10^9 heartbeats
# (scripts/check-command-heartbeats.py, which lists the exceptions).
#
# With CPC_PROOFS_BUDGET (minutes), this exits 3 when time is up before the
# build is complete, and a rerun continues. CI builds it this way when little
# is left to build; from scratch, it builds the rules in several jobs side by
# side instead (.github/workflows/cpc-proofs.yml).
#
# scripts/check-checker-soundness.sh, which typechecks Checker.lean and
# ApiCorrect.lean with the rules stubbed, is not needed here: both are built in
# full. Once they are, scripts/check-proof-axioms.sh prints the soundness
# theorems' axioms and fails on any beyond Lean's three.
run_cpc_proofs() {
  local args=(--with-checker --check-command-heartbeats)
  if [ -n "${CPC_PROOFS_JOBS:-}" ]; then
    args+=(--jobs "${CPC_PROOFS_JOBS}")
  fi
  if [ -n "${CPC_PROOFS_BUDGET:-}" ]; then
    args+=(--budget "${CPC_PROOFS_BUDGET}")
  fi

  echo "Building the whole CPC proof: every rule, then the checker's soundness theorem..."
  bash scripts/build-all-cpc-rules.sh "${args[@]}"

  echo "Checking the axioms of the soundness theorems..."
  bash scripts/check-proof-axioms.sh
}

run_cpcmini() {
  local targets=(
    CpcMini.Proofs.Checker
    CpcMini.Proofs.TypePreservation.Nonvacuity
  )

  echo "Compiling the CpcMini proofs..."
  lake -d verification build "${targets[@]}"
}

group="${1:-all}"
case "${group}" in
  regressions)
    configure_lean_toolchain
    run_regressions
    ;;
  cpc-proofs)
    configure_lean_toolchain
    run_cpc_proofs
    ;;
  cpcmini)
    configure_lean_toolchain
    run_cpcmini
    ;;
  checker-boundary)
    configure_lean_toolchain
    python3 scripts/check-checker-boundary.py --build
    ;;
  proof-hygiene)
    run_proof_hygiene
    ;;
  proof-modularity)
    run_proof_modularity
    ;;
  regeneration)
    run_regeneration
    ;;
  all)
    run_proof_hygiene
    run_proof_modularity
    run_regeneration skip
    configure_lean_toolchain
    run_regressions
    run_cpc_proofs
    run_cpcmini
    python3 scripts/check-checker-boundary.py --build
    ;;
  *)
    echo "Usage: $0 [all|regressions|cpc-proofs|cpcmini|checker-boundary|proof-hygiene|proof-modularity|regeneration]" >&2
    exit 2
    ;;
esac

echo "CI group '${group}' passed."
