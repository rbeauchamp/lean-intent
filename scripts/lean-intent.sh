#!/bin/sh
set -eu

SCRIPT_DIR="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH='' cd -- "$SCRIPT_DIR/.." && pwd)"
LOCAL_BIN="$REPO_ROOT/.lake/build/bin/lean-intent"

if [ -f "$LOCAL_BIN" ] && [ ! -L "$LOCAL_BIN" ] && [ -x "$LOCAL_BIN" ]; then
  exec "$LOCAL_BIN" "$@"
fi

if command -v lean-intent >/dev/null 2>&1; then
  exec lean-intent "$@"
fi

if [ -f "$REPO_ROOT/lakefile.toml" ] && command -v lake >/dev/null 2>&1; then
  (cd "$REPO_ROOT" && lake build --wfail lean-intent) >&2
  if [ -f "$LOCAL_BIN" ] && [ ! -L "$LOCAL_BIN" ] && [ -x "$LOCAL_BIN" ]; then
    exec "$LOCAL_BIN" "$@"
  fi
fi

echo "lean-intent: no native binary found. Install Lean 4 (elan) matching lean-toolchain and run 'lake build --wfail lean-intent' in $REPO_ROOT." >&2
exit 1
