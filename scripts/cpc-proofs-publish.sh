#!/usr/bin/env bash
#
# Publish the whole proof build (.lake/build and verification/.lake/build) as a
# pre-release of this repository, tagged build-<commit>, for the projects that
# import logos's proofs (Cpc.Proofs.Checker, CpcMini.Proofs.Checker) and would
# otherwise build them again: hours of Lean. CI's `publish` job runs it on main, once the build is
# complete (.github/workflows/cpc-proofs.yml).
#
#   scripts/cpc-proofs-publish.sh pack DIR
#       Pack the build, as it is, into DIR (which must not exist):
#       logos-build-<commit>-<os>-<arch>.tar.zst.00, .01, ... (tar, zstd -12,
#       in parts of at most 1900 MiB: GitHub takes assets below 2 GiB),
#       SHA256SUMS, and notes.md, the release's notes.
#   scripts/cpc-proofs-publish.sh release DIR
#       Publish DIR's parts and SHA256SUMS as the pre-release build-<commit>,
#       with notes.md: first as a draft, which only the repository's writers
#       see and which has no tag yet, then, once every file is uploaded, for
#       everyone, which creates the tag. So a release build-<commit> that can
#       be seen is complete. If it exists already, nothing is done.
#   scripts/cpc-proofs-publish.sh prune [--dry-run]
#       Delete the build-* pre-releases that are no longer kept, each with its
#       tag. Kept: the most recent CPC_PROOFS_KEEP_RELEASES (default 10), those
#       published in the last CPC_PROOFS_KEEP_DAYS days (default 30), and the
#       pinned ones, whose notes have a line that starts with `pinned` (e.g.
#       "pinned: pathos main"; edit the notes on GitHub to add or remove it).
#       Only pre-releases whose tag is build-<40 hex digits> are ever touched:
#       a build-* release made a full release is kept too. Drafts of them older
#       than a day (a publication that did not finish) are deleted as well.
#       --dry-run says what would be deleted, and deletes nothing.
#
# <commit> is HEAD's. `release` and `prune` need gh, with GH_TOKEN allowed to
# write the repository's contents, and act on GITHUB_REPOSITORY (as a workflow
# has it) or else on gh's default repository.
#
# To use a release: download its files (e.g. gh release download
# build-<commit> -R cvc5/logos), check them (sha256sum -c SHA256SUMS), and
# unpack them at the root of a checkout of <commit>: in a project that
# requires logos's verification package, that is
# .lake/packages/LogosVerification. Lake then takes the build as up to date
# when the Lean toolchain, the platform, Mathlib and its dependencies (with
# their oleans from Mathlib's cache) and logos's sources are the same as here:
# it decides by the hashes in the .trace files, not by paths or file times.

set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "${script_dir}/.."

dirs=(.lake/build verification/.lake/build)

commit="$(git rev-parse HEAD)"
tag="build-${commit}"
os="$(uname -s | tr '[:upper:]' '[:lower:]')"
arch="$(uname -m)"
base="logos-build-${commit}-${os}-${arch}.tar.zst"

repo_args() {
  if [ -n "${GITHUB_REPOSITORY:-}" ]; then
    echo "-R ${GITHUB_REPOSITORY}"
  fi
}

repo_path() {
  if [ -n "${GITHUB_REPOSITORY:-}" ]; then
    echo "repos/${GITHUB_REPOSITORY}"
  else
    echo "repos/{owner}/{repo}"
  fi
}

# The release id of the draft named TAG, if any (drafts have no tag yet, so
# `releases/tags/TAG` does not find them).
draft_ids() {
  gh api --paginate "$(repo_path)/releases?per_page=100" \
    --jq ".[] | select(.draft and .tag_name == \"$1\") | .id"
}

notes() {
  local lean mathlib run=""
  lean="$(cat lean-toolchain)"
  mathlib="$(jq -r '.packages[] | select(.name == "mathlib") | .rev' verification/lake-manifest.json)"
  if [ -n "${GITHUB_RUN_ID:-}" ]; then
    run="${GITHUB_SERVER_URL:-https://github.com}/${GITHUB_REPOSITORY}/actions/runs/${GITHUB_RUN_ID}"
  fi
  cat <<EOF
A CI build artifact, not a release of Logos: Lake's build of the whole proof
of CPC (every rule, \`Cpc.Proofs.Checker\`, \`Cpc.ApiCorrect\` and the rest of
the verification library) and of CpcMini's (\`CpcMini.Proofs.Checker\`), that
is \`.lake/build\` and \`verification/.lake/build\`, at commit ${commit}.

- Logos commit: ${commit}
- Lean: ${lean} (\`lean-toolchain\`)
- Mathlib: ${mathlib} (\`verification/lake-manifest.json\`), with its oleans from Mathlib's cache
- Platform: ${os} ${arch}
${run:+- Built by: ${run}
}
To use it, at the root of a checkout of ${commit} (in a project that requires
logos's verification package: \`.lake/packages/LogosVerification\`):

\`\`\`
gh release download ${tag} -R ${GITHUB_REPOSITORY:-cvc5/logos} -D build
(cd build && sha256sum -c SHA256SUMS)
cat build/${base}.* | zstd -dc | tar -xf -
\`\`\`

Lake takes it as up to date only with the same Lean, platform, Mathlib and
sources. Lean does not check an imported module's proofs again: using this
build trusts the CI run that made it.

Deleted (\`scripts/cpc-proofs-publish.sh prune\`) once it is neither one of
the ${CPC_PROOFS_KEEP_RELEASES:-10} most recent build releases nor less than ${CPC_PROOFS_KEEP_DAYS:-30} days old, unless
a line of these notes starts with \`pinned\` (e.g. "pinned: used by ...").
EOF
}

case "${1:-}" in
  pack)
    [ "$#" -eq 2 ] || { echo "Usage: $0 pack DIR" >&2; exit 2; }
    out="$2"
    [ ! -e "${out}" ] || { echo "error: ${out} exists" >&2; exit 2; }
    for d in "${dirs[@]}"; do
      [ -d "${d}" ] || { echo "error: no ${d}: nothing to pack" >&2; exit 1; }
    done
    mkdir -p "${out}"
    start=$(date +%s)
    tar -cf - "${dirs[@]}" | zstd -q -T0 -12 | split -b 1900M -d -a 2 - "${out}/${base}."
    (cd "${out}" && sha256sum "${base}".* > SHA256SUMS)
    notes > "${out}/notes.md"
    echo "Packed $(du -csh "${dirs[@]}" | tail -1 | cut -f1) into $(ls "${out}/${base}".* | wc -l) parts, $(du -ch "${out}/${base}".* | tail -1 | cut -f1), in $(( $(date +%s) - start )) s."
    cat "${out}/SHA256SUMS"
    ;;
  release)
    [ "$#" -eq 2 ] || { echo "Usage: $0 release DIR" >&2; exit 2; }
    out="$2"
    [ -f "${out}/SHA256SUMS" ] && [ -f "${out}/notes.md" ] || { echo "error: ${out} is not packed ($0 pack)" >&2; exit 2; }
    # shellcheck disable=SC2046
    if [ "$(gh release view "${tag}" $(repo_args) --json isDraft --jq .isDraft 2>/dev/null)" = false ]; then
      echo "${tag} is published already; nothing to do."
      exit 0
    fi
    # A draft of an earlier attempt that did not finish: start again.
    for id in $(draft_ids "${tag}"); do
      echo "Deleting an unfinished draft of ${tag} (release ${id})."
      gh api -X DELETE "$(repo_path)/releases/${id}" >/dev/null
    done
    start=$(date +%s)
    # shellcheck disable=SC2046
    gh release create "${tag}" $(repo_args) --draft --prerelease --target "${commit}" \
      --title "Proof build ${commit:0:12}" --notes-file "${out}/notes.md" \
      "${out}/${base}".* "${out}/SHA256SUMS"
    ids="$(draft_ids "${tag}")"
    [ "$(wc -w <<< "${ids}")" -eq 1 ] || { echo "error: expected one draft of ${tag}, found: ${ids:-none}" >&2; exit 1; }
    gh api -X PATCH "$(repo_path)/releases/${ids}" -F draft=false --jq .html_url
    echo "Published ${tag} in $(( $(date +%s) - start )) s."
    ;;
  prune)
    dry_run=false
    case "${2:-}" in
      '') ;;
      --dry-run) dry_run=true ;;
      *) echo "Usage: $0 prune [--dry-run]" >&2; exit 2 ;;
    esac
    keep_count="${CPC_PROOFS_KEEP_RELEASES:-10}"
    keep_days="${CPC_PROOFS_KEEP_DAYS:-30}"
    now="$(date -u +%s)"
    # Tag, id, draft, pinned, date (published, or created for a draft); the
    # most recent first.
    releases="$(gh api --paginate "$(repo_path)/releases?per_page=100" --jq '
      .[] | select(.tag_name | test("^build-[0-9a-f]{40}$")) | select(.prerelease)
      | [.tag_name, (.id | tostring), (.draft | tostring),
         ((.body // "") | split("\n") | any(test("^\\s*pinned\\b"; "i")) | tostring),
         (.published_at // .created_at)] | @tsv' | sort -t$'\t' -k5,5r)"
    rank=0 deleted=0 kept=0
    while IFS=$'\t' read -r t id draft pinned date; do
      [ -n "${t}" ] || continue
      age_days=$(( (now - $(date -u -d "${date}" +%s)) / 86400 ))
      if [ "${draft}" = true ]; then
        # Not counted among the kept: an unfinished publication.
        if [ "${age_days}" -ge 1 ]; then
          echo "Delete the draft ${t} (release ${id}, ${date})."
          if [ "${dry_run}" = false ]; then
            gh api -X DELETE "$(repo_path)/releases/${id}" >/dev/null < /dev/null
          fi
          deleted=$((deleted + 1))
        fi
        continue
      fi
      reason=""
      if [ "${rank}" -lt "${keep_count}" ]; then reason="one of the ${keep_count} most recent"
      elif [ "${age_days}" -lt "${keep_days}" ]; then reason="${age_days} days old"
      elif [ "${pinned}" = true ]; then reason="pinned"
      fi
      rank=$((rank + 1))
      if [ -n "${reason}" ]; then
        echo "Keep ${t} (${date}): ${reason}."
        kept=$((kept + 1))
        continue
      fi
      echo "Delete ${t} (${date}) and its tag."
      if [ "${dry_run}" = false ]; then
        # shellcheck disable=SC2046
        gh release delete "${t}" $(repo_args) --cleanup-tag --yes < /dev/null
      fi
      deleted=$((deleted + 1))
    done <<< "${releases}"
    if [ "${dry_run}" = true ]; then
      echo "Would keep ${kept} build releases and delete ${deleted}."
    else
      echo "Kept ${kept} build releases, deleted ${deleted}."
    fi
    ;;
  *)
    sed -n '3,42p' "$0" >&2
    exit 2
    ;;
esac
