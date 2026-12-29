#!/usr/bin/env bash
# Build with the very same Node installation that will run the child.
# The smoke test verifies both host settings in an isolated subprocess.
set -euo pipefail
build() {
  local binary=$1 include version out
  version=$("$binary" -p 'process.version')
  include=$("$binary" -p 'require("node:path").resolve(require("node:path").dirname(process.execPath), "../include/node")')
  test -f "$include/node.h"
  out="target/test262-atomic-permit/$version"
  mkdir -p "$out"
  local flags=(-shared)
  if [[ $(uname -s) == Darwin ]]; then
    flags=(-bundle -undefined dynamic_lookup)
  fi
  "${CXX:-c++}" -std=c++20 -O1 -Wall -Wextra -fPIC "${flags[@]}" -isystem "$include" \
    test262/atomic-permit.cc -o "$out/host.node"
  "$binary" test262/atomic-permit-smoke.mjs
}
build node
