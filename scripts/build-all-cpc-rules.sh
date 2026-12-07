#!/usr/bin/env bash

set -euo pipefail

usage() {
  cat <<'USAGE'
Usage: scripts/build-all-cpc-rules.sh [options]

Build every CPC proof rule under Cpc/Proofs/Rules and show Lake's verbose
build progress.

The rules (or the modules --targets lists) are built in one Lake invocation,
and with --with-checker the rest of the library in a second. Lake builds in
parallel across all cores; -jN caps that at N Lean processes. Lake keeps what
it built, so rerunning the script resumes from completed work.

A step that fails does not stop the build: the remaining steps still run, so
that one build reports every broken proof. The errors of each failed step are
printed when it fails (each error once, however many steps run into it), and
the script exits 1 at the end.

Options:
  -jN, --jobs N        Set LEAN_NUM_THREADS=N: at most N Lean processes at
                       once (default: all cores).
  --with-checker       After the rules, build the rest of the verification
                       library: Cpc.Proofs.Checker, Cpc.ApiCorrect and the few
                       modules that no rule imports. This is the whole proof.
  --package PKG        Cpc (default) or CpcMini.
  --targets FILE       Build the modules FILE lists, one a line, instead of
                       every rule. With --with-checker, FILE may be empty.
                       CI's parallel build (scripts/cpc-proofs-plan.py) gives
                       each job its part this way.
  --budget MINUTES     Stop after MINUTES: the Lake invocation running then is
                       stopped, none is started after it, and the exit status
                       is 3 unless everything got built. What Lake finished is
                       kept, so a later run continues.
  --check              Build nothing: exit 0 if every target is built and up
                       to date, 1 if not. With --check-command-heartbeats, it
                       also checks their build, and exits 4 if a command used
                       too many heartbeats.
  --check-command-heartbeats
                       After the build, exit 1 if a Lean command used more
                       heartbeats than scripts/check-command-heartbeats.py
                       allows (2*10^9, except the commands it lists). Lake
                       replays what it logged for a module built earlier, so a
                       build restored from a cache is checked too. CI builds
                       this way.
  --log FILE           Progress, one line per Lake invocation, and the output
                       of each failed invocation beside it as FILE.<step>.fail
                       (default: .lake/build-all-cpc-rules.log).
  --dry-run            Print the planned Lake commands without running them.
  --clean              Clean verification build artifacts before building.
  --clean-only         Clean verification build artifacts and exit.
  -h, --help           Show this help.

Exit status: 0 when everything is built, 1 when a step failed (or, with
--check-command-heartbeats, a command used too many), 2 for a usage error, 3 when
the budget ran out first. With --check: 0, 1 or 4, as above.

Examples:
  scripts/build-all-cpc-rules.sh
  scripts/build-all-cpc-rules.sh --clean
  scripts/build-all-cpc-rules.sh -j4
  scripts/build-all-cpc-rules.sh --dry-run
  scripts/build-all-cpc-rules.sh --clean-only
  scripts/build-all-cpc-rules.sh --with-checker --budget 150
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
jobs=""
dry_run=false
with_checker=false
package=Cpc
budget=""
check=false
check_heartbeats=false
log=""
targets_file=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --clean) do_clean=true ;;
    --clean-only) do_clean=true; build=false ;;
    -j) jobs="${2:-}"; shift ;;
    -j*) jobs="${1#-j}" ;;
    --jobs) jobs="${2:-}"; shift ;;
    --jobs=*) jobs="${1#--jobs=}" ;;
    --with-checker) with_checker=true ;;
    --package) package="${2:-}"; shift ;;
    --package=*) package="${1#--package=}" ;;
    --budget) budget="${2:-}"; shift ;;
    --budget=*) budget="${1#--budget=}" ;;
    --check) check=true ;;
    --check-command-heartbeats) check_heartbeats=true ;;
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

case "${jobs}" in
  '') ;;
  *[!0-9]*) die "invalid job count: ${jobs}" ;;
  *)
    [ "${jobs}" -gt 0 ] || die "job count must be greater than zero"
    export LEAN_NUM_THREADS="${jobs}"
    ;;
esac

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

# With --check-command-heartbeats, the output of every Lake invocation, which
# check-command-heartbeats.py reads once they are over.
build_output="${log}.output"

# Whether every target is built and up to date, without building anything.
# Lake decides by the hashes of the sources and of what they import, not by
# file times, so a build restored from a cache counts if it matches. Lake's
# output goes to $1 (default: nowhere).
all_built() {
  lake -d verification build --no-build "${targets[@]}" > "${1:-/dev/null}" 2>&1
}

if [ "${check}" = true ]; then
  replayed=/dev/null
  if [ "${check_heartbeats}" = true ]; then
    mkdir -p "$(dirname "${build_output}")"
    replayed="${build_output}"
  fi
  if ! all_built "${replayed}"; then
    echo "Not built, or not up to date: ${what}."
    exit 1
  fi
  echo "Built and up to date: ${what}."
  # Lake replays what each module logged when it was built, profiler lines
  # included, so a build restored from a cache is checked like a new one.
  if [ "${check_heartbeats}" = true ] &&
    ! python3 "${script_dir}/check-command-heartbeats.py" "${build_output}"; then
    exit 4
  fi
  exit 0
fi

# With --check-command-heartbeats, Lake runs even then: it replays what each
# module logged, which the check reads.
if [ "${dry_run}" != true ] && [ "${do_clean}" != true ] &&
  [ "${check_heartbeats}" != true ] && all_built; then
  echo "Built and up to date already: ${what}."
  exit 0
fi

if [ -n "${targets_file}" ]; then
  echo "Modules: ${#modules[@]}, from ${targets_file}"
else
  echo "Rules directory: ${package}/Proofs/Rules"
  echo "Rule count: ${#modules[@]}"
fi
if [ -n "${jobs}" ]; then
  echo "LEAN_NUM_THREADS: ${jobs}"
fi
if [ "${with_checker}" = true ]; then
  echo "Then: ${library}, the checker's soundness theorem and the rest"
fi
if [ -n "${budget}" ]; then
  echo "Budget: ${budget} minutes"
fi
if [ "${check_heartbeats}" = true ]; then
  echo "Then: the command heartbeats (scripts/check-command-heartbeats.py)"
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

if [ "${dry_run}" != true ]; then
  mkdir -p "$(dirname "${log}")"
  : > "${log}"
  : > "${seen_errors}"
  if [ "${check_heartbeats}" = true ]; then
    : > "${build_output}"
  fi
fi

start=$(date +%s)
deadline=""
if [ -n "${budget}" ]; then
  deadline=$((start + budget * 60))
fi
failed_steps=()
unfinished=0
rc=0

# lake_build LABEL SECONDS TARGET...: one Lake invocation, stopped after SECONDS
# if that is not empty. Sets rc.
lake_build() {
  local label="$1" seconds="$2"
  shift 2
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
  ${limit[@]+"${limit[@]}"} lake -d verification --verbose --no-ansi build "$@" 2>&1 \
    | annotate_progress | tee "${log}.current"
  rc="${PIPESTATUS[0]}"
  set -e
  if [ "${in_ci}" = true ]; then
    echo "::endgroup::"
  fi
}

# step LABEL TARGET...: build TARGETs, record the outcome in the log, and print
# the errors if the build failed. Past the deadline, the step is skipped and
# counted as unfinished.
step() {
  local label="$1"
  shift

  if [ "${dry_run}" = true ]; then
    printf '%s: %slake -d verification --verbose --no-ansi build' "${label}" "${jobs:+LEAN_NUM_THREADS=${jobs} }"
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

  echo "==> ${label} ($# target(s))"
  lake_build "${label}" "${seconds}" "$@"
  if [ "${check_heartbeats}" = true ]; then
    cat "${log}.current" >> "${build_output}"
  fi
  if [ "${rc}" -ne 0 ] && [ -n "${deadline}" ] && [ "$(date +%s)" -ge "${deadline}" ]; then
    # Stopped at the deadline, or failed just before it. Either way the next
    # run builds this step again, and finds out.
    unfinished=$((unfinished + 1))
    echo "${label}: stopped (out of time) after $(( $(date +%s) - t0 ))s: $*" >> "${log}"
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

# With --targets and --with-checker, the list may be empty.
if [ "${#modules[@]}" -gt 0 ]; then
  if [ -n "${targets_file}" ]; then
    step "Listed modules" "${modules[@]}"
  else
    step "Rules" "${modules[@]}"
  fi
fi

if [ "${with_checker}" = true ]; then
  step "${library}" "${library}"
fi

if [ "${dry_run}" = true ]; then
  if [ "${check_heartbeats}" = true ]; then
    echo "Then: python3 scripts/check-command-heartbeats.py ${build_output}"
  fi
  exit 0
fi

# Once the build is over, so that an expensive command does not cut it short.
costly_commands=false
if [ "${check_heartbeats}" = true ]; then
  echo
  python3 "${script_dir}/check-command-heartbeats.py" "${build_output}" || costly_commands=true
fi

summary="${what}: ${#failed_steps[@]} step(s) failed, ${unfinished} unfinished (out of time)"
if [ "${costly_commands}" = true ]; then
  summary+=", commands used too many heartbeats"
fi
summary+=", $(( $(date +%s) - start ))s"
echo "${summary}" >> "${log}"
echo
echo "${summary}"
if [ "${#failed_steps[@]}" -gt 0 ]; then
  echo "Failed steps (their errors are above, their output in ${log}.*.fail):" >&2
  printf '  %s\n' "${failed_steps[@]}" >&2
  exit 1
fi
if [ "${costly_commands}" = true ]; then
  exit 1
fi
if [ "${unfinished}" -gt 0 ]; then
  echo "Out of time after ${budget} minutes. Run again to continue: Lake keeps what it built."
  exit 3
fi
