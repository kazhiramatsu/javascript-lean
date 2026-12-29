#!/usr/bin/env bash
# The callable, undetectable object is a V8 host capability. Keep both
# the binary and the synthetic probe tied to the exact Node installation.
set -euo pipefail
build() {
  local binary=$1 include version out
  version=$("$binary" -p 'process.version')
  include=$("$binary" -p 'require("node:path").resolve(require("node:path").dirname(process.execPath), "../include/node")')
  test -f "$include/node.h"
  out="target/test262-html-dda/$version"
  mkdir -p "$out"
  local flags=(-shared)
  if [[ $(uname -s) == Darwin ]]; then
    flags=(-bundle -undefined dynamic_lookup)
  fi
  "${CXX:-c++}" -std=c++20 -O1 -Wall -Wextra -fPIC "${flags[@]}" -isystem "$include" \
    test262/html-dda.cc -o "$out/host.node"
  "$binary" test262/html-dda-smoke.mjs
}
build node
if [[ ${1:-} == --both ]]; then build "${TEST262_TEMPORAL_NODE:?}"; fi
