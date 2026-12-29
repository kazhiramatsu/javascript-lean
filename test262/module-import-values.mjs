import assert from "node:assert/strict";

const sources = new Map(Object.entries({
  "test/language/module-code/top-level-await/await-dynamic-import-resolution.js": "moduleAwaitExports",
  "test/language/module-code/top-level-await/dynamic-import-resolution.js": "moduleThenExports",
  "test/language/module-code/top-level-await/dynamic-import-rejection.js": "moduleImportFailure",
  "test/language/module-code/top-level-await/syntax/await-expr-dyn-import.js": "moduleImportCatch"
}));
const known = new Set(sources.values());

export const importValueProfile = path => sources.get(path);
export const importValue = profile => known.has(profile);

export function importValueMetadata(row,profile) {
  const {path} = row;
  assert.equal(sources.get(path),profile,path);
  assert.ok(known.has(profile),path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  const absent = profile === "moduleImportCatch", rejected = profile === "moduleImportFailure";
  assert.deepEqual(row.flags,absent ? ["module"] : ["module","async"],path);
  assert.deepEqual(row.features,["top-level-await","dynamic-import"],path);
  assert.deepEqual(row.modes,["module"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.harness,absent ? ["assert.js","sta.js"] :
    ["assert.js","sta.js","doneprintHandle.js"],path);
  return {absent,rejected,comparisons:rejected ? 2 : 3};
}

export function importValueResults(test,ctx,entry,requests,opened,modules,events) {
  const {path,dependencies,imported} = test;
  assert.equal(entry.status,"evaluated",path);
  assert.deepEqual(entry.moduleRequests,[],path);
  assert.equal(dependencies.length,imported.absent ? 0 : 1,path);
  const name = imported.absent ? "foo" : dependencies[0].specifier;
  assert.deepEqual(requests,[name],path);
  assert.equal(modules.size,dependencies.length+1,path);
  assert.deepEqual([...opened],dependencies.map(d => d.specifier),path);
  assert.equal(events.length,1,path);
  const [event] = events;
  assert.equal(event.failed,imported.absent || imported.rejected,path);
  if (event.failed) {
    assert.equal(Object.getPrototypeOf(event.result),ctx.TypeError.prototype,path);
    assert.equal(event.result.constructor,ctx.TypeError,path);
  }
  if (imported.absent) return;
  const child = modules.get(name);
  assert.deepEqual(child.moduleRequests,[],path);
  if (imported.rejected) {
    assert.equal(child.status,"errored",path);
    assert.equal(event.result,child.error,path);
    assert.ok(Object.hasOwn(child.error,"message"),path);
  } else {
    assert.equal(child.status,"evaluated",path);
    assert.equal(event.result,child.namespace,path);
    assert.ok(!("then" in child.namespace),path);
    assert.deepEqual(Object.keys(child.namespace),["default","x","y"],path);
  }
}
