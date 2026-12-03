#!/usr/bin/env bash

set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "${script_dir}/.." && pwd)"
cd "${repo_root}"

# shellcheck source=lean-toolchain-env.sh
source "${script_dir}/lean-toolchain-env.sh"
logos_configure_lean_toolchain

# Direct Mathlib imports in Cpc/SmtReal.lean, CpcMini/SmtReal.lean,
# Cpc/Proofs/RealBridge.lean and Cpc/SmtModel.lean (and CpcMini's). Fetching
# also includes their transitive imports. Keep this list in sync when adding
# Mathlib imports; CI's dependency-cache key includes this script so those
# changes fetch and save a fresh cache.
modules=(
  Mathlib.Algebra.Order.Archimedean.Real.Basic
  Mathlib.Data.Rat.Floor
  Mathlib.Data.Set.Finite.Basic
  Mathlib.Tactic.Ring
  Mathlib.Tactic.Linarith
  Mathlib.Tactic.FieldSimp
  Mathlib.Tactic.NormNum
  Mathlib.Tactic.Positivity
)
lake -d verification exe cache get "${modules[@]}"

# The cache leaves out some modules of the packages Mathlib depends on
# (Batteries, ImportGraph, Qq, Plausible, ProofWidgets, LeanSearchClient:
# about 160, seconds to build). Build them here, so that they are part of the
# dependencies CI saves, and a restored proof build is up to date as it is.
lake -d verification build "${modules[@]}"
