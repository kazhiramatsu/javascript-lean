import assert from "node:assert/strict";
import { typedImmutableProfile as baseProfile, typedImmutableMetadata as baseMetadata,
  immutableFlag, immutableNode, observeTypedImmutable } from "./typed-immutable.mjs";
import { typedImmutableAtomicProfile as atomProfile, typedImmutableAtomicMetadata as atomMetadata,
  observeTypedImmutableAtomic } from "./typed-immutable-atomic.mjs";

import { typedImmutableBufferBrandProfile, typedImmutableBufferBrandMetadata,
  observeTypedImmutableBufferBrand } from "./typed-immutable-buffer-brand.mjs";

import { typedImmutableBufferSurfaceProfile, typedImmutableBufferSurfaceMetadata,
  observeTypedImmutableBufferSurface } from "./typed-immutable-buffer-surface.mjs";

import { typedImmutableBufferProtectProfile, typedImmutableBufferProtectMetadata,
  observeTypedImmutableBufferProtect } from "./typed-immutable-buffer-protect.mjs";

import { typedImmutableBufferCopyProfile, typedImmutableBufferCopyMetadata,
  observeTypedImmutableBufferCopy } from "./typed-immutable-buffer-copy.mjs";

import { typedImmutableBufferSliceProfile, typedImmutableBufferSliceMetadata,
  observeTypedImmutableBufferSlice } from "./typed-immutable-buffer-slice.mjs";

import { typedImmutableBufferConversionsProfile, typedImmutableBufferConversionsMetadata,
  observeTypedImmutableBufferConversions } from "./typed-immutable-buffer-conversions.mjs";

import { typedImmutableDataViewProfile, typedImmutableDataViewMetadata,
  observeTypedImmutableDataView } from "./typed-immutable-data-view.mjs";

import { typedImmutableUint8Profile, typedImmutableUint8Metadata,
  observeTypedImmutableUint8 } from "./typed-immutable-uint8.mjs";

const runtimes = [
  [typedImmutableDataViewProfile, typedImmutableDataViewMetadata, observeTypedImmutableDataView],
  [typedImmutableUint8Profile, typedImmutableUint8Metadata, observeTypedImmutableUint8],
  [typedImmutableBufferConversionsProfile, typedImmutableBufferConversionsMetadata, observeTypedImmutableBufferConversions],
  [typedImmutableBufferSliceProfile, typedImmutableBufferSliceMetadata, observeTypedImmutableBufferSlice],
  [typedImmutableBufferCopyProfile, typedImmutableBufferCopyMetadata, observeTypedImmutableBufferCopy],
  [typedImmutableBufferProtectProfile, typedImmutableBufferProtectMetadata, observeTypedImmutableBufferProtect],
  [typedImmutableBufferSurfaceProfile, typedImmutableBufferSurfaceMetadata, observeTypedImmutableBufferSurface],
  [typedImmutableBufferBrandProfile, typedImmutableBufferBrandMetadata, observeTypedImmutableBufferBrand],
  [atomProfile, atomMetadata, observeTypedImmutableAtomic],
  [baseProfile, baseMetadata, observeTypedImmutable],
];

export function typedImmutableProfile(path) {
  for (const [identify] of runtimes) {
    const profile = identify(path);
    if (profile) return profile;
  }
}

function runtime(row,profile) {
  const matches = runtimes.filter(([identify]) => identify(row.path));
  assert.equal(matches.length,1,row.path);
  const [identify,metadata,observe] = matches[0];
  assert.equal(identify(row.path),profile,row.path);
  metadata(row,profile);
  return observe;
}

export function typedImmutableMetadata(row,profile) {
  runtime(row,profile);
}
export const immutableFeature = profile => typeof profile === "string" && profile.startsWith("typedImmutable");
export { immutableFlag, immutableNode };

// This flag changes the factory roster in testTypedArray.js. Only opt
// in for a registered proposal case, in its own native process.
export function observeImmutable(cases,harness) {
  if (!cases.length) return;
  const seen=new Set();
  let observations=0;
  const failures=[];
  for (const c of cases) {
    const {row,profile}=c;
    assert.ok(immutableFeature(profile),row.path);
    assert.notEqual(profile,"typedImmutableUint8","immutable byte writes must reproduce the disagreement");
    assert.ok(!seen.has(row.path),row.path);
    seen.add(row.path);
    const observe = runtime(row,profile);
    try {
      observations+=observe(c,harness);
    } catch (cause) {
      failures.push(new Error(`${row.path} (${row.modes.join(", ")}): ${cause.message}`,{cause}));
    }
  }
  if (failures.length) throw new AggregateError(failures,
    failures.map(f=>f.message).join("\n"));
  return {node:immutableNode,flag:immutableFlag,files:seen.size,observations};
}
