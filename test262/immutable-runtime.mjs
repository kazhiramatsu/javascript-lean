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
  const failures=[];
  for (const c of cases) {
    const {row,profile}=c;
    assert.ok(immutableFeature(profile),row.path);
    assert.ok(!seen.has(row.path),row.path);
    seen.add(row.path);
    typedImmutableMetadata(row,profile);
    try {
      observations+=observeTypedImmutable(c,harness);
    } catch (cause) {
      failures.push(new Error(`${row.path} (${row.modes.join(", ")}): ${cause.message}`,{cause}));
    }
  }
  if (failures.length) throw new AggregateError(failures,
    failures.map(f=>f.message).join("\n"));
  return {node:immutableNode,flag:immutableFlag,files:seen.size,observations};
}
