#!/usr/bin/env bash
# Run from the package root after building the selected modules with Lake.
set -euo pipefail
printf 'workspace=%s\nhost=%s\n' "$PWD" "$(hostname)"
lean --version
for m in "${@:-Perko.Main}"; do
  f=".lake/build/lib/lean/${m//./\/}.olean"
  test -f "$f"
  printf '+ lake env leanchecker -v %s\n' "$m"
  if lake env leanchecker -v "$m"; then
    printf 'exit=0 module=%s\n' "$m"
  else
    rc=$?
    printf 'exit=%s module=%s\n' "$rc" "$m"
    exit "$rc"
  fi
done
