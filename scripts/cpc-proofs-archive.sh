#!/usr/bin/env bash
#
# Pack and unpack Lake's proof build (.lake/build and verification/.lake/build)
# for the jobs of CI's parallel proof build (.github/workflows/cpc-proofs.yml),
# which pass their builds to each other as artifacts.
#
#   scripts/cpc-proofs-archive.sh list LIST
#       Write the files of the build, sorted, one a line, to LIST, and their
#       checksums to LIST.sums.
#   scripts/cpc-proofs-archive.sh create ARCHIVE [LIST]
#       Pack the build into ARCHIVE (tar, zstd): all of it, or with LIST, what
#       this job built on top of what it unpacked: the files not in LIST, and
#       the files of LIST whose contents changed since (by LIST.sums). The
#       latter happens when the base restored an earlier build whose rules are
#       out of date: the batch builds them again, and its copies must win.
#   scripts/cpc-proofs-archive.sh extract BASE [ARCHIVE...]
#       Unpack BASE, then each ARCHIVE in turn, keeping file times. The
#       ARCHIVEs' files replace BASE's; a file in more than one ARCHIVE is
#       reported, as a warning (the jobs build disjoint sets of modules), and
#       the last one's copy is kept.
#
# Each module's outputs (.olean, .ilean, .trace, .c and their .hash files) are
# files of their own, so a build that is the union of the jobs' is what one
# job building it all would have left, and Lake takes it as such: it decides by
# the hashes in the .trace files, which are the same.

set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "${script_dir}/.."

dirs=(.lake/build verification/.lake/build)

in_ci=false
[ "${GITHUB_ACTIONS:-}" = true ] && in_ci=true

warn() {
  if [ "${in_ci}" = true ]; then
    echo "::warning::$*"
  else
    echo "warning: $*" >&2
  fi
}

list_build() {
  local existing=()
  for d in "${dirs[@]}"; do
    [ -d "${d}" ] && existing+=("${d}")
  done
  if [ "${#existing[@]}" -gt 0 ]; then
    find "${existing[@]}" -type f | LC_ALL=C sort
  fi
}

size() {
  du -h "$1" | cut -f1
}

case "${1:-}" in
  list)
    [ "$#" -eq 2 ] || { echo "Usage: $0 list LIST" >&2; exit 2; }
    list_build > "$2"
    # Their checksums, for `create`: Lake may touch a file's time without
    # changing it, so contents decide what this job built.
    tr '\n' '\0' < "$2" | xargs -0 -r sha1sum > "$2.sums"
    echo "$(wc -l < "$2") files in the build."
    ;;
  create)
    [ "$#" -ge 2 ] && [ "$#" -le 3 ] || { echo "Usage: $0 create ARCHIVE [LIST]" >&2; exit 2; }
    archive="$2"; before="${3:-}"
    files="$(mktemp)"
    if [ -n "${before}" ]; then
      list_build | LC_ALL=C comm -13 "${before}" - > "${files}"
      # Files of the unpacked build that this job built again (removed ones
      # are left out: Lake does not remove a module's outputs).
      [ -f "${before}.sums" ] || { echo "error: ${before}.sums is missing (written by \`list\`)." >&2; exit 1; }
      rebuilt="$(mktemp)"
      (sha1sum -c --quiet "${before}.sums" 2>/dev/null || true) \
        | sed -n 's/: FAILED$//p' | while IFS= read -r f; do
            if [ -f "${f}" ]; then echo "${f}"; fi
          done > "${rebuilt}"
      if [ -s "${rebuilt}" ]; then
        echo "$(wc -l < "${rebuilt}") files of the unpacked build were built again here."
        LC_ALL=C sort -u "${files}" "${rebuilt}" -o "${files}"
      fi
      rm -f "${rebuilt}"
    else
      list_build > "${files}"
    fi
    tar -cf - -T "${files}" | zstd -q -T0 -3 -o "${archive}" -f
    echo "Packed $(wc -l < "${files}") files into ${archive} ($(size "${archive}"))."
    rm -f "${files}"
    ;;
  extract)
    shift
    [ "$#" -gt 0 ] || { echo "Usage: $0 extract BASE [ARCHIVE...]" >&2; exit 2; }
    zstd -q -dc "$1" | tar -xf -
    echo "Unpacked $1 ($(size "$1"))."
    shift
    seen="$(mktemp)"
    for archive in "$@"; do
      names="$(mktemp)"
      zstd -q -dc "${archive}" | tar -xvf - > "${names}"
      echo "Unpacked $(wc -l < "${names}") files from ${archive} ($(size "${archive}"))."
      dup="$(LC_ALL=C sort "${names}" | LC_ALL=C comm -12 "${seen}" - | wc -l)"
      if [ "${dup}" -gt 0 ]; then
        warn "${dup} files of ${archive} were in an archive unpacked before it, e.g. $(LC_ALL=C sort "${names}" | LC_ALL=C comm -12 "${seen}" - | head -3 | tr '\n' ' ')"
      fi
      LC_ALL=C sort -u "${seen}" "${names}" -o "${seen}"
      rm -f "${names}"
    done
    rm -f "${seen}"
    ;;
  *)
    sed -n '3,20p' "$0" >&2
    exit 2
    ;;
esac
