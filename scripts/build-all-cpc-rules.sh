#!/usr/bin/env bash

set -euo pipefail

usage() {
  cat <<'USAGE'
Usage: scripts/build-all-cpc-rules.sh [options]

Build every CPC proof rule under Cpc/Proofs/Rules and show Lake's verbose
build progress.

By default, rules are built one at a time. Lake still caches shared
dependencies, so rerunning the script resumes from completed work. This avoids
keeping several memory-hungry Lean compiler processes resident simultaneously.

Use --batch-size to trade memory for speed. --all-at-once restores the old,
maximum-parallelism behavior and can require a large amount of RAM.

With --jobs N greater than one, Lake runs up to N Lean processes at once. The
modules known to need the most memory (HEAVY in this script) are then built
first, one at a time (what each imports before it, N at a time), and the other
rules after them.

A step that fails does not stop the build: the remaining steps still run, so
that one build reports every broken proof. The errors of each failed step are
printed when it fails (each error once, however many steps run into it), and
the script exits 1 at the end.

Options:
  -bN, --batch-size N  Rule targets per Lake invocation (default: 1).
  -jN, --jobs N        Lake runtime threads per invocation (default: 1).
  --all-at-once        Build every rule in one Lake invocation (high memory).
  --with-checker       After the rules, build the rest of the verification
                       library: Cpc.Proofs.Checker, Cpc.ApiCorrect and the few
                       modules that no rule imports. This is the whole proof.
  --package PKG        Cpc (default) or CpcMini.
  --targets FILE       Build the modules FILE lists, one a line, instead of
                       every rule (the heavy ones among them first, as above).
                       With --with-checker, FILE may be empty. CI's parallel
                       build (scripts/cpc-proofs-plan.py) gives each job its
                       part this way.
  --budget MINUTES     Stop after MINUTES: the Lake invocation running then is
                       stopped, none is started after it, and the exit status
                       is 3 unless everything got built. What Lake finished is
                       kept, so a later run continues.
  --check              Build nothing: exit 0 if every target is built and up
                       to date, 1 if not.
  --log FILE           Progress, one line per Lake invocation, and the output
                       of each failed invocation beside it as FILE.<step>.fail
                       (default: .lake/build-all-cpc-rules.log).
  --dry-run            Print the planned Lake commands without running them.
  --clean              Clean verification build artifacts before building.
  --clean-only         Clean verification build artifacts and exit.
  -h, --help           Show this help.

Exit status: 0 when everything is built, 1 when a step failed, 2 for a usage
error, 3 when the budget ran out first.

Examples:
  scripts/build-all-cpc-rules.sh
  scripts/build-all-cpc-rules.sh --clean
  scripts/build-all-cpc-rules.sh --batch-size 2
  scripts/build-all-cpc-rules.sh --batch-size 1 -j1
  scripts/build-all-cpc-rules.sh --batch-size 4 --dry-run
  scripts/build-all-cpc-rules.sh --all-at-once
  scripts/build-all-cpc-rules.sh --clean-only
  scripts/build-all-cpc-rules.sh --with-checker --batch-size 50 -j3 --budget 150
  scripts/build-all-cpc-rules.sh --with-checker --check
USAGE
}

die() {
  echo "error: $*" >&2
  exit 2
}

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "${script_dir}/.." && pwd)"

do_clean=false
build=true
jobs=1
batch_size=1
all_at_once=false
dry_run=false
with_checker=false
package=Cpc
budget=""
check=false
log=""
targets_file=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --clean) do_clean=true ;;
    --clean-only) do_clean=true; build=false ;;
    -b) batch_size="${2:-}"; shift ;;
    -b*) batch_size="${1#-b}" ;;
    --batch-size) batch_size="${2:-}"; shift ;;
    --batch-size=*) batch_size="${1#--batch-size=}" ;;
    -j) jobs="${2:-}"; shift ;;
    -j*) jobs="${1#-j}" ;;
    --jobs) jobs="${2:-}"; shift ;;
    --jobs=*) jobs="${1#--jobs=}" ;;
    --all-at-once) all_at_once=true ;;
    --with-checker) with_checker=true ;;
    --package) package="${2:-}"; shift ;;
    --package=*) package="${1#--package=}" ;;
    --budget) budget="${2:-}"; shift ;;
    --budget=*) budget="${1#--budget=}" ;;
    --check) check=true ;;
    --targets) targets_file="${2:-}"; shift ;;
    --targets=*) targets_file="${1#--targets=}" ;;
    --log) log="${2:-}"; shift ;;
    --log=*) log="${1#--log=}" ;;
    --dry-run) dry_run=true ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; die "unknown argument: $1" ;;
  esac
  shift
done

case "${batch_size}" in
  *[!0-9]*|'') die "invalid batch size: ${batch_size}" ;;
esac
[ "${batch_size}" -gt 0 ] || die "batch size must be greater than zero"

case "${jobs}" in
  *[!0-9]*|'') die "invalid job count: ${jobs}" ;;
esac
[ "${jobs}" -gt 0 ] || die "job count must be greater than zero"

case "${budget}" in
  '') ;;
  *[!0-9]*) die "invalid budget (a number of minutes): ${budget}" ;;
  *) [ "${budget}" -gt 0 ] || die "budget must be greater than zero" ;;
esac

case "${package}" in
  Cpc|CpcMini) ;;
  *) die "unknown package: ${package} (Cpc or CpcMini)" ;;
esac

rules_dir="${repo_root}/${package}/Proofs/Rules"
[ -d "${rules_dir}" ] || die "rules directory not found: ${rules_dir}"

# The whole of a package's proof is its verification library (see
# verification/lakefile.toml), whose globs take in every rule, the checker's
# soundness theorem and what builds on it.
library="${package}Verification"
if [ "${with_checker}" = true ]; then
  what="${package}'s proof rules and ${library}"
else
  what="${package}'s proof rules"
fi

# The modules that needed the most memory in a full build: over about 4.5 GB
# each, for the Lake invocation that built them with what they import (measured
# on 2026-12-01, at 2db2e487). Translation.Full alone needs 8.74 GiB, more than
# half of a 16 GB CI runner, so these are built one at a time when --jobs lets
# Lake run several Lean processes: two of them side by side could exhaust it.
# A module that needs this much and is missing here is still built, side by
# side with others; should a Lean process be killed for it, its step is run
# again with one process. A module that no longer exists is skipped.
HEAVY=(
  Cpc.Proofs.Translation.Full
  Cpc.Proofs.Rules.String_ext
  Cpc.Proofs.Rules.Arith_mult_abs_comparison
  Cpc.Proofs.Rules.Bv_bitblast_step
  Cpc.Proofs.Rules.Str_len_update_inv
  Cpc.Proofs.Rules.Seq_eval_op
  Cpc.Proofs.Rules.Re_loop_star
  Cpc.Proofs.Rules.Re_unfold_pos
  Cpc.Proofs.Rules.Bv_and_concat_pullup2
  Cpc.Proofs.Rules.Arith_mod_over_mod_mult
  Cpc.Proofs.Rules.Arith_mod_over_mod
  Cpc.Proofs.Rules.Aci_norm
)

cd "${repo_root}"

if [ -z "${log}" ]; then
  log="${repo_root}/.lake/build-all-cpc-rules.log"
fi
case "${log}" in
  /*) ;;
  *) log="${PWD}/${log}" ;;
esac

if [ "${do_clean}" = true ]; then
  echo "==> Cleaning verification build artifacts"
  if [ "${dry_run}" = true ]; then
    echo "lake -d verification clean"
  else
    lake -d verification clean
  fi
fi

if [ "${build}" != true ]; then
  exit 0
fi

if [ "${dry_run}" != true ]; then
  # shellcheck source=lean-toolchain-env.sh
  source "${script_dir}/lean-toolchain-env.sh"
  logos_configure_lean_toolchain
fi

# Collect every rule module from its source file.
modules=()
while IFS= read -r file; do
  rel_file="${file#"${repo_root}/"}"
  module="${rel_file%.lean}"
  module="${module//\//.}"
  modules+=("${module}")
done < <(find "${rules_dir}" -maxdepth 1 -type f -name '*.lean' | sort)

[ "${#modules[@]}" -gt 0 ] || die "no rule files found under ${rules_dir}"

# Or the modules a file lists.
if [ -n "${targets_file}" ]; then
  [ -f "${targets_file}" ] || die "no such file: ${targets_file}"
  modules=()
  while read -r module; do
    [ -n "${module}" ] || continue
    [ -f "${repo_root}/${module//.//}.lean" ] || die "no source for ${module} (from ${targets_file})"
    modules+=("${module}")
  done < "${targets_file}"
  [ "${#modules[@]}" -gt 0 ] || [ "${with_checker}" = true ] || die "no modules listed in ${targets_file}"
fi

# What a complete build has built: the library takes in the rules.
if [ "${with_checker}" = true ]; then
  targets=("${library}")
else
  targets=("${modules[@]}")
fi

# Whether every target is built and up to date, without building anything.
# Lake decides by the hashes of the sources and of what they import, not by
# file times, so a build restored from a cache counts if it matches.
all_built() {
  lake -d verification build --no-build "${targets[@]}" >/dev/null 2>&1
}

if [ "${check}" = true ]; then
  if all_built; then
    echo "Built and up to date: ${what}."
    exit 0
  fi
  echo "Not built, or not up to date: ${what}."
  exit 1
fi

if [ "${dry_run}" != true ] && [ "${do_clean}" != true ] && all_built; then
  echo "Built and up to date already: ${what}."
  exit 0
fi

if [ -n "${targets_file}" ]; then
  echo "Modules: ${#modules[@]}, from ${targets_file}"
else
  echo "Rules directory: ${package}/Proofs/Rules"
  echo "Rule count: ${#modules[@]}"
fi
if [ "${all_at_once}" = true ]; then
  echo "Build mode: all at once (high memory)"
else
  echo "Build mode: batches of ${batch_size} rule target(s)"
fi
echo "LEAN_NUM_THREADS: ${jobs}"
if [ "${with_checker}" = true ]; then
  echo "Then: ${library}, the checker's soundness theorem and the rest"
fi
if [ -n "${budget}" ]; then
  echo "Budget: ${budget} minutes"
fi
echo "Progress log: ${log}"
echo

# Inside GitHub Actions, each Lake invocation's output is a collapsed group of
# the log, and its errors are printed after the group, where they can be seen.
in_ci=false
if [ "${GITHUB_ACTIONS:-}" = true ]; then
  in_ci=true
fi

# Lake's verbose output, without its command lines, annotated with the file
# each progress line is about.
annotate_progress() {
  awk '
  {
    line = $0

    if (match(line, /\[[0-9]+\/[0-9]+\][[:space:]]+(Building|Compiling|Built|Replayed)[[:space:]]+Cpc[^[:space:]]*/)) {
      progress = substr(line, RSTART, RLENGTH)
      split(progress, parts, /[[:space:]]+/)

      step = parts[1]
      status = parts[2]
      target = parts[3]

      file = target
      gsub(/\./, "/", file)
      file = file ".lean"

      if (status == "Building" || status == "Compiling") {
        label = "compiling"
      } else {
        label = tolower(status)
      }

      annotation = step " " label " " file
      if (annotation != last_annotation) {
        print "==> " annotation
        last_annotation = annotation
      }
    }

    if (line ~ /^trace: \.> /) {
      fflush()
      next
    }

    print line
    fflush()
  }
'
}

# The errors in a failed invocation's output, each message with the lines that
# belong to it (up to the next line Lake starts itself), and the targets Lake
# says failed. An error printed for an earlier step is not printed again, only
# counted: a broken module that many rules import fails every batch that needs
# it. Inside GitHub Actions, each new error is also an annotation, which GitHub
# shows on the run's summary page.
seen_errors="${log}.errors"

print_errors() {
  awk -v seen_file="${seen_errors}" -v in_ci="${in_ci}" '
  BEGIN {
    while ((getline l < seen_file) > 0) seen[l] = 1
    close(seen_file)
    max_lines = 200
  }
  function flush() {
    if (key == "") return
    if (key in seen) {
      repeated++
    } else {
      seen[key] = 1
      print key >> seen_file
      if (shown < max_lines) {
        print block > "/dev/stderr"
        shown += lines
      } else {
        hidden++
      }
      if (in_ci == "true" && match(key, /^error: [^:]+\.lean:[0-9]+:[0-9]+: /)) {
        loc = substr(key, 8, RLENGTH - 9)
        msg = substr(key, RLENGTH + 1)
        split(loc, p, ":")
        file = p[1]
        sub(/^(\.\.?\/)+/, "", file)
        gsub(/%/, "%25", msg)
        print "::error file=" file ",line=" p[2] ",col=" p[3] "::" msg
      }
    }
    key = ""
    block = ""
  }
  /^error: (build failed|Lean exited with code 1)$/ { flush(); next }
  /^error: / { flush(); key = $0; block = $0; lines = 1; next }
  /^Some required targets logged failures:/ { flush(); failures = 1; next }
  failures && /^- / { failed_targets = failed_targets " " substr($0, 3); next }
  /^(warning|info|trace): / || /^==> / || /^[^ ]+ \[[0-9]+\/[0-9]+\]/ { flush(); next }
  key != "" {
    if (lines < 40) block = block "\n" $0
    lines++
  }
  END {
    flush()
    if (failed_targets != "") print "Failed targets:" failed_targets > "/dev/stderr"
    if (hidden > 0) print "(" hidden " more errors: see this step'"'"'s output in the progress log)" > "/dev/stderr"
    if (repeated > 0) print "(" repeated " errors printed for an earlier step already)" > "/dev/stderr"
  }
  ' "$1"
}

# Whether an invocation's output says that a Lean process was killed (Lake
# reports `Lean exited with code 137`, as for the kernel's out-of-memory killer)
# or ran out of memory, in which case the step is run again with one Lean
# process.
looks_out_of_memory() {
  grep -qE 'Lean exited with code 137|out of memory|std::bad_alloc' "$1"
}

if [ "${dry_run}" != true ]; then
  mkdir -p "$(dirname "${log}")"
  : > "${log}"
  : > "${seen_errors}"
fi

start=$(date +%s)
deadline=""
if [ -n "${budget}" ]; then
  deadline=$((start + budget * 60))
fi
failed_steps=()
unfinished=0
rc=0

# lake_build LABEL THREADS SECONDS TARGET...: one Lake invocation, with THREADS
# Lean processes at most, stopped after SECONDS if that is not empty. Sets rc.
lake_build() {
  local label="$1" threads="$2" seconds="$3"
  shift 3
  local limit=()
  if [ -n "${seconds}" ]; then
    # timeout signals its whole process group, so Lake's Lean processes stop
    # with it.
    limit=(timeout --kill-after=60 "${seconds}")
  fi
  if [ "${in_ci}" = true ]; then
    echo "::group::${label}"
  fi
  set +e
  LEAN_NUM_THREADS="${threads}" ${limit[@]+"${limit[@]}"} \
    lake -d verification --verbose --no-ansi build "$@" 2>&1 \
    | annotate_progress | tee "${log}.current"
  rc="${PIPESTATUS[0]}"
  set -e
  if [ "${in_ci}" = true ]; then
    echo "::endgroup::"
  fi
}

# step LABEL THREADS TARGET...: build TARGETs, record the outcome in the log,
# and print the errors if the build failed. Past the deadline, the step is
# skipped and counted as unfinished.
step() {
  local label="$1" threads="$2"
  shift 2

  if [ "${dry_run}" = true ]; then
    printf '%s: LEAN_NUM_THREADS=%s lake -d verification --verbose --no-ansi build' "${label}" "${threads}"
    printf ' %q' "$@"
    echo
    return
  fi

  local t0 seconds=""
  t0=$(date +%s)
  if [ -n "${deadline}" ]; then
    seconds=$((deadline - t0))
    if [ "${seconds}" -le 0 ]; then
      unfinished=$((unfinished + 1))
      echo "${label}: skipped (out of time): $*" >> "${log}"
      return
    fi
  fi

  echo "==> ${label} ($# target(s), up to ${threads} Lean process(es))"
  lake_build "${label}" "${threads}" "${seconds}" "$@"
  if [ "${rc}" -ne 0 ] && [ -n "${deadline}" ] && [ "$(date +%s)" -ge "${deadline}" ]; then
    # Stopped at the deadline, or failed just before it. Either way the next
    # run builds this step again, and finds out.
    unfinished=$((unfinished + 1))
    echo "${label}: stopped (out of time) after $(( $(date +%s) - t0 ))s: $*" >> "${log}"
    return
  fi
  if [ "${rc}" -ne 0 ] && [ "${threads}" -gt 1 ] && looks_out_of_memory "${log}.current"; then
    echo "==> ${label}: a Lean process was killed, maybe for lack of memory; again with one Lean process"
    echo "${label}: rc=${rc} after $(( $(date +%s) - t0 ))s, a Lean process killed: $*" >> "${log}"
    step "${label} (again)" 1 "$@"
    return
  fi
  echo "${label}: rc=${rc} after $(( $(date +%s) - t0 ))s: $*" >> "${log}"
  if [ "${rc}" -ne 0 ]; then
    failed_steps+=("${label}")
    cp "${log}.current" "${log}.${label//[^A-Za-z0-9._-]/_}.fail"
    echo "error: ${label} failed (exit status ${rc}):" >&2
    print_errors "${log}.current"
  fi
}

# The modules of this project MODULE imports, from the import lines of its
# header (Lean's and Mathlib's have no source here).
project_imports() {
  local module
  sed -nE 's/^[[:space:]]*((public|private|meta)[[:space:]]+)*import[[:space:]]+(all[[:space:]]+)?([A-Za-z0-9_.]+).*/\4/p' \
    "${repo_root}/${1//.//}.lean" | sort -u | while read -r module; do
      if [ -f "${repo_root}/${module//.//}.lean" ]; then
        echo "${module}"
      fi
    done
}

rest=("${modules[@]}")

# With several Lean processes at a time, the heavy modules first, one at a time.
# What a heavy module imports is built before it, several at a time: that is
# hundreds of modules for some (Translation.Full needs Cpc.Logos and most of
# the translation proofs), over an hour more with one Lean process at a time.
# With --targets, only the heavy modules listed.
if [ "${jobs}" -gt 1 ] && [ "${all_at_once}" != true ] && [ "${package}" = Cpc ]; then
  listed=" ${modules[*]} "
  heavy=" "
  for module in "${HEAVY[@]}"; do
    [ -f "${repo_root}/${module//.//}.lean" ] || continue
    if [ -n "${targets_file}" ]; then
      case "${listed}" in *" ${module} "*) ;; *) continue ;; esac
    fi
    heavy+="${module} "
    mapfile -t deps < <(project_imports "${module}")
    if [ "${#deps[@]}" -gt 0 ]; then
      step "Imports of heavy module ${module}" "${jobs}" "${deps[@]}"
    fi
    step "Heavy module ${module}" 1 "${module}"
  done
  rest=()
  for module in "${modules[@]}"; do
    case "${heavy}" in
      *" ${module} "*) ;;
      *) rest+=("${module}") ;;
    esac
  done
fi

if [ "${all_at_once}" = true ] && [ "${#rest[@]}" -gt 0 ]; then
  batch_size="${#rest[@]}"
fi
batch_count=$(( (${#rest[@]} + batch_size - 1) / batch_size ))
batch_number=1
for ((first = 0; first < ${#rest[@]}; first += batch_size)); do
  batch=("${rest[@]:first:batch_size}")
  step "Rule batch ${batch_number}/${batch_count}" "${jobs}" "${batch[@]}"
  batch_number=$((batch_number + 1))
done

if [ "${with_checker}" = true ]; then
  step "${library}" "${jobs}" "${library}"
fi

if [ "${dry_run}" = true ]; then
  exit 0
fi

summary="${what}: ${#failed_steps[@]} step(s) failed, ${unfinished} unfinished (out of time), $(( $(date +%s) - start ))s"
echo "${summary}" >> "${log}"
echo
echo "${summary}"
if [ "${#failed_steps[@]}" -gt 0 ]; then
  echo "Failed steps (their errors are above, their output in ${log}.*.fail):" >&2
  printf '  %s\n' "${failed_steps[@]}" >&2
  exit 1
fi
if [ "${unfinished}" -gt 0 ]; then
  echo "Out of time after ${budget} minutes. Run again to continue: Lake keeps what it built."
  exit 3
fi
