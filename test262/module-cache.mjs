import assert from "node:assert/strict";

const requests = new Map(Object.entries({
  "test/language/module-code/top-level-await/import-evaluated-non-root-module.js": {
    "first": "./import-evaluated-non-root-module_FIXTURE.js",
    "target": "./import-evaluated-non-root-module_FIXTURE.js"
  },
  "test/language/module-code/top-level-await/module-graphs-does-not-hang.js": {
    "first": "./module-graphs-parent-tla_FIXTURE.js",
    "target": "./module-graphs-grandparent-tla_FIXTURE.js"
  },
  "test/staging/top-level-await/tla-hang-entry.js": {
    "first": "./parent-tla_FIXTURE.js",
    "target": "./grandparent-tla_FIXTURE.js"
  }
}));

export const cacheProfile = path => requests.has(path) ? "moduleCache" : undefined;

export function cacheMetadata(row) {
  const {path} = row;
  assert.ok(requests.has(path),path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.flags,["module","async"],path);
  assert.deepEqual(row.features,["top-level-await"],path);
  assert.deepEqual(row.modes,["module"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js"],path);
  return requests.get(path);
}

// Evaluate the static graph first. A repeated request must see the
// same evaluated record. A new parent must start with no such record.
export function beforeImport(test,modules,entry,referrer,name,attrs,phase) {
  const {first,target} = test.cache;
  assert.equal(referrer,entry,test.path);
  assert.equal(name,target,test.path);
  assert.equal(phase,"evaluation",test.path);
  assert.deepEqual(Reflect.ownKeys(attrs),[],test.path);
  assert.deepEqual(entry.moduleRequests.map(x => x.specifier),[first],test.path);
  assert.equal(modules.get(first)?.status,"evaluated",test.path);
  assert.equal(modules.has(target),first === target,test.path);
  return modules.get(first);
}

export function cacheResults(test,records,opened,modules,initial,returned) {
  const {first,target} = test.cache;
  const {path} = test;
  assert.deepEqual(records,[target],path);
  assert.deepEqual([...opened].sort(),test.dependencies.map(d => d.specifier).sort(),path);
  assert.equal(modules.size,1+test.dependencies.length,path);
  assert.equal(initial,modules.get(first),path);
  for (const mod of modules.values()) assert.equal(mod.status,"evaluated",path);
  const child = modules.get(target);
  assert.equal(returned.length,1,path);
  assert.equal(returned[0],child.namespace,path);
  assert.ok(!("then" in child.namespace),path);
  if (first === target) {
    assert.equal(returned[0],initial.namespace,path);
    assert.ok(Object.hasOwn(returned[0],"x"),path);
  } else assert.deepEqual(child.moduleRequests.map(x => x.specifier),[first],path);
}
