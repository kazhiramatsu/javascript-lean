#!/usr/bin/env bash
# A separate executable for the Temporal, upsert and Iterator.concat profiles. Never change PATH.
set -euo pipefail
archive=node-v26.15.1-linux-x64.tar.xz
dir=$(mktemp -d "${RUNNER_TEMP:?}/temporal.XXXXXXXX")
cd "$dir"
curl -q --proto '=https' --fail --silent --show-error --location --retry 3 --max-time 180 \
  "https://nodejs.org/dist/v26.15.1/$archive" -o "$archive"
echo "382e7f8a496c242fcfa2063d23d7904cb5b0629a6cb059e26548f047511e41ae  $archive" | sha256sum --check -
tar -xJf "$archive" --strip-components=1 \
  node-v26.15.1-linux-x64/bin/node node-v26.15.1-linux-x64/include/node
echo "TEST262_TEMPORAL_NODE=$dir/bin/node" >> "${GITHUB_ENV:?}"
