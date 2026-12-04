#!/usr/bin/env bash
#
# Pack and unpack Lake's proof build (.lake/build and verification/.lake/build)
# for the jobs of CI's parallel proof build (.github/workflows/cpc-proofs.yml),
# which pass their builds to each other as artifacts.
#
#   scripts/cpc-proofs-archive.sh list LIST
#       Write the files of the build, sorted, one a line, to LIST.
#   scripts/cpc-proofs-archive.sh create ARCHIVE [LIST]
#       Pack the build into ARCHIVE (tar, zstd): all of it, or with LIST, the
#       files not in LIST (what this job built on top of what it unpacked).
#       Files in LIST changed since are reported, as warnings: the jobs build
#       disjoint sets of modules, and none is to touch another's files.
#   scripts/cpc-proofs-archive.sh extract ARCHIVE...
#       Unpack each ARCHIVE in turn, keeping file times. A file in more than
#       one is reported, as a warning; the last one's copy is kept.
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
    echo "$(wc -l < "$2") files in the build."
    ;;
  create)
    [ "$#" -ge 2 ] && [ "$#" -le 3 ] || { echo "Usage: $0 create ARCHIVE [LIST]" >&2; exit 2; }
    archive="$2"; before="${3:-}"
    files="$(mktemp)"
    if [ -n "${before}" ]; then
      list_build | LC_ALL=C comm -13 "${before}" - > "${files}"
      # A file of the unpacked build that is newer than the list was written
      # by this job.
      changed=0
      while read -r f; do
        if [ -f "${f}" ] && [ "${f}" -nt "${before}" ]; then
          [ "${changed}" -lt 20 ] && warn "rewritten here, though unpacked from another job: ${f}"
          changed=$((changed + 1))
        fi
      done < "${before}"
      [ "${changed}" -eq 0 ] || warn "${changed} files of the unpacked build were rewritten by this job."
    else
      list_build > "${files}"
    fi
    tar -cf - -T "${files}" | zstd -q -T0 -3 -o "${archive}" -f
    echo "Packed $(wc -l < "${files}") files into ${archive} ($(size "${archive}"))."
    rm -f "${files}"
    ;;
  extract)
    shift
    [ "$#" -gt 0 ] || { echo "Usage: $0 extract ARCHIVE..." >&2; exit 2; }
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
