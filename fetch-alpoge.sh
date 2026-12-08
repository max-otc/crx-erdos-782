#!/bin/sh
# Downloads the statement files of L. Alpöge that this repository needs into
# Alpoge/ and checks each file against Alpoge/SHA256SUMS. The files are not
# part of this repository; all rights in them stay with their author.
# Source: his release tarball, pinned by SHA-256. If that fails, a public copy
# at a fixed commit, with the same per-file check.
# Needs: curl, tar, and shasum or sha256sum. Runs no downloaded code.
# Usage: ./fetch-alpoge.sh
set -eu

FILES="UniformBombieriLang"
MODULE_HEADER=yes

TARBALL_URL="https://alpo.ge/statements_only.tar.gz"
TARBALL_SHA256="8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796"
MIRROR_URL="https://raw.githubusercontent.com/jconorgrogan/statements_only/78e5d15b86d2307097d43735db2698c6f052e600/orig_statements_only"

cd "$(dirname "$0")"

sha256() {
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | cut -d ' ' -f 1
  else
    sha256sum "$1" | cut -d ' ' -f 1
  fi
}

# want NAME: the released SHA-256 of NAME.lean, from Alpoge/SHA256SUMS.
want() {
  awk -v p="Alpoge/$1.lean" '$2 == p { print $1 }' Alpoge/SHA256SUMS
}

# check DIR: each needed file in DIR has its released SHA-256.
check() {
  for f in $FILES; do
    w="$(want "$f")"
    [ -n "$w" ] || { echo "fetch-alpoge: no SHA-256 for $f in Alpoge/SHA256SUMS" >&2; return 1; }
    [ -f "$1/$f.lean" ] || { echo "fetch-alpoge: $f.lean missing" >&2; return 1; }
    [ "$(sha256 "$1/$f.lean")" = "$w" ] || { echo "fetch-alpoge: SHA-256 mismatch for $f.lean" >&2; return 1; }
  done
}

from_tarball() {
  curl -fsSL --proto '=https' --retry 2 --max-time 120 -o "$tmp/statements_only.tar.gz" "$TARBALL_URL" || return 1
  [ "$(sha256 "$tmp/statements_only.tar.gz")" = "$TARBALL_SHA256" ] || { echo "fetch-alpoge: tarball SHA-256 mismatch" >&2; return 1; }
  mkdir "$tmp/tar" || return 1
  for f in $FILES; do
    tar -xzf "$tmp/statements_only.tar.gz" -C "$tmp/tar" "statements_only/$f.lean" || return 1
  done
  check "$tmp/tar/statements_only"
}

from_mirror() {
  mkdir "$tmp/mirror" || return 1
  for f in $FILES; do
    curl -fsSL --proto '=https' --retry 2 --max-time 60 -o "$tmp/mirror/$f.lean" "$MIRROR_URL/$f.lean" || return 1
  done
  check "$tmp/mirror"
}

tmp="$(mktemp -d "${TMPDIR:-/tmp}/fetch-alpoge.XXXXXX")"
cleanup() {
  rm -f "$tmp/statements_only.tar.gz" "$tmp"/tar/statements_only/*.lean "$tmp"/mirror/*.lean "$tmp"/out/*.lean
  rmdir "$tmp/tar/statements_only" "$tmp/tar" "$tmp/mirror" "$tmp/out" "$tmp" 2>/dev/null || true
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

if from_tarball; then
  src="$tmp/tar/statements_only"
else
  echo "fetch-alpoge: tarball not verified; trying the mirror" >&2
  if from_mirror; then
    src="$tmp/mirror"
  else
    echo "fetch-alpoge: FAIL: no source verified" >&2
    exit 1
  fi
fi

mkdir "$tmp/out"
for f in $FILES; do
  if [ "$MODULE_HEADER" = yes ]; then
    # Lean's module system: the module header replaces the first two lines
    # (`import Mathlib` and a blank line); the rest is unchanged.
    { printf 'module\n\npublic import Mathlib\n\n@[expose] public section\n\n'; tail -n +3 "$src/$f.lean"; } > "$tmp/out/$f.lean"
  else
    cp "$src/$f.lean" "$tmp/out/$f.lean"
  fi
  mv "$tmp/out/$f.lean" "Alpoge/$f.lean"
done
echo "fetch-alpoge: OK: $FILES"
