import assert from "node:assert/strict";
import { typedImmutableProfile, typedImmutableMetadata, immutableFlag, immutableNode, observeTypedImmutable } from "./typed-immutable.mjs";

export { typedImmutableProfile, typedImmutableMetadata };
export const immutableFeature = profile => typeof profile === "string" && profile.startsWith("typedImmutable");
export { immutableFlag, immutableNode };

// This flag changes the factory roster in testTypedArray.js. Only opt
// in for a registered proposal case, in its own native process.
export function observeImmutable(cases,harness) {
  if (!cases.length) return;
  const seen=new Set();
  let observations=0;
  for (const c of cases) {
    const {row,profile}=c;
    assert.ok(immutableFeature(profile),row.path);
    assert.ok(!seen.has(row.path),row.path);
    seen.add(row.path);
    typedImmutableMetadata(row,profile);
    observations+=observeTypedImmutable(c,harness);
  }
  return {node:immutableNode,flag:immutableFlag,files:seen.size,observations};
}
