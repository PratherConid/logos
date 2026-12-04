#!/usr/bin/env bash
#
# Remove this ref's GitHub Actions cache entries whose key starts with PREFIX,
# except KEEP, the entry just saved, which supersedes them. Without KEEP, remove
# all of them.
#
#   scripts/ci-cache-prune.sh PREFIX [KEEP]
#
# For CI (.github/workflows): the repository has 10 GB of cache, and GitHub
# evicts the least recently used entries beyond that. Each save of a build adds
# an entry under a new key, and the older ones stay until they are evicted,
# which is how the cache once filled up with the builds of every commit of every
# pull request. Pruning after each save keeps one entry per ref and prefix.
#
# Only the entries of this ref (CACHE_REF if set, else GITHUB_REF) are
# touched: a pull request's run
# never removes main's entries, nor another pull request's. Needs gh, and
# GH_TOKEN with `actions: write`, GITHUB_REPOSITORY and GITHUB_REF, as a
# workflow has them. cpc-proofs-cleanup.yml sets CACHE_REF to the closed pull
# request's ref (GitHub does not start a workflow that sets a variable named
# GITHUB_*).
#
# A failure to list or remove an entry is reported and is not an error. The
# cache is only fuller for it, and GitHub evicts what is left. That is the
# normal case for a pull request from a fork, whose token is read-only.

set -uo pipefail

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ] || [ -z "$1" ]; then
  echo "Usage: scripts/ci-cache-prune.sh PREFIX [KEEP]" >&2
  exit 2
fi
prefix="$1"
keep="${2:-}"
case "${keep}" in
  ''|"${prefix}"*) ;;
  *) echo "error: ${keep} does not start with ${prefix}" >&2; exit 2 ;;
esac
: "${GITHUB_REPOSITORY:?}"
ref="${CACHE_REF:-${GITHUB_REF:?}}"

# The API matches `key` as a prefix.
if ! entries="$(gh api --paginate -X GET "repos/${GITHUB_REPOSITORY}/actions/caches" \
    -f key="${prefix}" -f ref="${ref}" -F per_page=100 \
    --jq '.actions_caches[] | "\(.id) \(.size_in_bytes) \(.key)"')"; then
  echo "::warning::Could not list the cache entries ${prefix}* of ${ref}."
  exit 0
fi

# An entry to keep that is not listed may not have been saved at all, in which
# case the entries it would supersede are still the most recent there are.
if [ -n "${keep}" ] && ! awk -v k="${keep}" '$3 == k { found = 1 } END { exit !found }' <<< "${entries}"; then
  echo "${keep} is not listed for ${ref}; nothing removed."
  exit 0
fi

removed=0
while read -r id size key; do
  [ -n "${id}" ] || continue
  [ "${key}" != "${keep}" ] || continue
  case "${key}" in "${prefix}"*) ;; *) continue ;; esac
  if gh api -X DELETE "repos/${GITHUB_REPOSITORY}/actions/caches/${id}" >/dev/null; then
    echo "Removed ${key} ($((size / 1048576)) MiB)."
    removed=$((removed + 1))
  else
    echo "::warning::Could not remove the cache entry ${key}."
  fi
done <<< "${entries}"
echo "Removed ${removed} cache entries ${prefix}* of ${ref}${keep:+, keeping ${keep}}."
