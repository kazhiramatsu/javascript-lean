import assert from "node:assert/strict";

const prefix = "test/language/module-code/top-level-await/";
const paths = new Map([
  [prefix + "dfs-invariant.js","moduleSchedule"],
  [prefix + "pending-async-dep-from-cycle.js","moduleScheduleCycle"],
]);

export const schedule = profile => profile === "moduleSchedule" || profile === "moduleScheduleCycle";
export const scheduleProfile = path => paths.get(path);

export function scheduleMetadata(row,profile) {
  const {path} = row;
  const array = profile === "moduleScheduleCycle";
  assert.ok(schedule(profile),path);
  assert.equal(scheduleProfile(path),profile,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.modes,["module"],path);
  assert.deepEqual(row.flags,array ? ["module","async"] : ["module"],path);
  assert.deepEqual(row.features,array ? ["top-level-await"] : ["top-level-await","globalThis"],path);
  assert.deepEqual(row.includes,array ? ["compareArray.js"] : [],path);
  assert.deepEqual(row.harness,["assert.js","sta.js",...(array ? ["doneprintHandle.js","compareArray.js"] : [])],path);
}

// The graph is static. Every supplied record must be reached, and the
// successful entry assertion must refer to a newly initialized binding.
export function scheduleResults(test,ctx,requests,opened,modules) {
  const {path} = test;
  assert.deepEqual(requests,[],path);
  assert.equal(test.dependencies.length,4,path);
  assert.deepEqual([...opened].sort(),test.dependencies.map(d => d.specifier).sort(),path);
  assert.equal(modules.size,5,path);
  for (const mod of modules.values()) assert.equal(mod.status,"evaluated",path);
  assert.ok(Object.hasOwn(ctx,test.log),path);
  if (test.log === "logs") {
    assert.ok(Array.isArray(ctx.logs),path);
    assert.equal(ctx.logs.length,5,path);
    for (const s of ctx.logs) assert.equal(typeof s,"string",path);
  } else assert.equal(typeof ctx.test262,"string",path);
}
