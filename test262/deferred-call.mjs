// The baseline host rejects dynamic deferred calls. Check only ordinary
// Script parsing with the pinned runtime and keep every such case outside
// matched coverage. Never run these calls under the experimental flag.
import assert from "node:assert/strict";
import { Script } from "node:vm";

export const deferredSyntaxError = "Unexpected identifier 'defer'";
export const deferredCalls = Object.freeze({
  dynamicDeferredDormant: 16, dynamicDeferredClosure: 4,
  dynamicDeferredLeaf: 18, dynamicDeferredLeafSloppy: 4, asyncDeferredAbrupt: 16,
});
export const deferredCall = profile => Object.hasOwn(deferredCalls,profile);

const directory = "test/language/expressions/dynamic-import/";
export const deferredCallPath = path => path.startsWith(directory) &&
  (path.startsWith(directory+"syntax/valid/") || path.startsWith(directory+"catch/")) &&
  path.includes("-import-defer-");

export function validateDeferredCall(row,profile,names) {
  assert.ok(deferredCall(profile) && deferredCallPath(row.path),row.path);
  const asynchronous = profile === "asyncDeferredAbrupt";
  const sloppy = profile === "dynamicDeferredLeafSloppy";
  const leaf = sloppy || profile === "dynamicDeferredLeaf";
  assert.equal(row.path.startsWith(directory+"catch/"),asynchronous,row.path);
  assert.deepEqual([row.phase,row.type],["positive",null],row.path);
  assert.deepEqual(row.modes,sloppy ? ["sloppy"] : ["sloppy","strict"],row.path);
  assert.deepEqual(row.flags,["generated",...(asynchronous ? ["async"] : sloppy ? ["noStrict"] : [])],row.path);
  assert.deepEqual(row.includes,[],row.path);
  assert.deepEqual(row.features,["import-defer","dynamic-import",
    ...(!leaf && row.features.includes("async-iteration") ? ["async-iteration"] : [])],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js",...(asynchronous ? ["doneprintHandle.js"] : [])],row.path);
  if (names !== undefined) {
    assert.ok(asynchronous || leaf,row.path);
    assert.deepEqual(names,asynchronous ? [] : ["./empty_FIXTURE.js"],row.path);
  }
}

export function observeDeferredCall({row,profile,source,dependencies}) {
  validateDeferredCall(row,profile,dependencies?.map(d => d.specifier));
  const graph = profile === "asyncDeferredAbrupt" || profile.startsWith("dynamicDeferredLeaf");
  assert.equal(Array.isArray(dependencies),graph,row.path);
  assert.equal(process.version,"v25.2.1");
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    assert.throws(() => new Script(text,{filename:row.path}),
      e => e?.constructor === SyntaxError && e.message === deferredSyntaxError,row.path);
  }
  return row.modes.length;
}
