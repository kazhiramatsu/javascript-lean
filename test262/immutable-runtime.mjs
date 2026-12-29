import assert from "node:assert/strict";
import { typedImmutableProfile as baseProfile, typedImmutableMetadata as baseMetadata,
  immutableFlag, immutableNode, observeTypedImmutable } from "./typed-immutable.mjs";
import { typedImmutableAtomicProfile as atomProfile, typedImmutableAtomicMetadata as atomMetadata,
  observeTypedImmutableAtomic } from "./typed-immutable-atomic.mjs";

export const typedImmutableProfile = path => atomProfile(path) ?? baseProfile(path);
export function typedImmutableMetadata(row,profile) {
  if (profile === "typedImmutableAtomic" || atomProfile(row.path)) return atomMetadata(row,profile);
  return baseMetadata(row,profile);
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
    assert.ok(!seen.has(row.path),row.path);
    seen.add(row.path);
    typedImmutableMetadata(row,profile);
    try {
      const observe = profile === "typedImmutableAtomic" ? observeTypedImmutableAtomic : observeTypedImmutable;
      observations+=observe(c,harness);
    } catch (cause) {
      failures.push(new Error(`${row.path} (${row.modes.join(", ")}): ${cause.message}`,{cause}));
    }
  }
  if (failures.length) throw new AggregateError(failures,
    failures.map(f=>f.message).join("\n"));
  return {node:immutableNode,flag:immutableFlag,files:seen.size,observations};
}
