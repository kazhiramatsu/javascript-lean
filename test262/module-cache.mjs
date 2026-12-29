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

const overlapPath = "test/language/module-code/top-level-await/unobservable-global-async-evaluation-count-reset.js";

export function overlapMetadata(row) {
  const {path} = row;
  assert.equal(path, overlapPath);
  assert.equal(row.phase, "positive", path);
  assert.equal(row.type, null, path);
  assert.deepEqual(row.flags, ["module", "async"], path);
  assert.deepEqual(row.features, ["top-level-await", "dynamic-import", "promise-with-resolvers"], path);
  assert.deepEqual(row.modes, ["module"], path);
  assert.deepEqual(row.includes, ["compareArray.js"], path);
  assert.deepEqual(row.harness, ["assert.js", "sta.js", "doneprintHandle.js", "compareArray.js"], path);
}

export function overlapAssertions(ctx, path) {
  const calls = [];
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray, {
    apply(target, receiver, args) {
      const [log, expected] = args;
      calls.push({ log, snapshot: Array.from(log), expected: Array.from(expected) });
      return Reflect.apply(target, receiver, args);
    },
  });
  return log => {
    assert.equal(calls.length, 1, path);
    assert.equal(calls[0].log, log, path);
    assert.deepEqual(calls[0].snapshot, ["A", "D"], path);
    assert.deepEqual(calls[0].expected, calls[0].snapshot, path);
    assert.deepEqual(Array.from(log), calls[0].snapshot, path);
  };
}

export function overlapResults(test, entry, requests, opened, modules, evaluations) {
  const { path } = test;
  const [a,b,c,d,e,setup] = ["a","b","c","d","e","setup"].map(part =>
    "./unobservable-global-async-evaluation-count-reset-" + part + "_FIXTURE.js");
  assert.deepEqual(requests, [a,c,d], path);
  assert.deepEqual([...opened].sort(), [a,b,c,d,e,setup], path);
  assert.equal(modules.size, 7, path);
  assert.deepEqual([...evaluations.keys()], [entry, modules.get(a), modules.get(c), modules.get(d)], path);
  const edges = (m, names) => {
    assert.equal(m.status, "evaluated", path);
    assert.deepEqual(m.moduleRequests.map(r => r.specifier), names, path);
  };
  edges(entry, [setup]);
  edges(modules.get(a), [setup,b]);
  edges(modules.get(b), [setup]);
  edges(modules.get(c), []);
  edges(modules.get(d), [setup,e,b]);
  edges(modules.get(e), [setup]);
  edges(modules.get(setup), []);
  return modules.get(setup).namespace.logs;
}

const dfsPath = "test/language/module-code/verify-dfs.js";
export const cacheProfile = path => path === overlapPath ? "moduleOverlap" : path === dfsPath ? "moduleDfs" :
  requests.has(path) ? "moduleCache" : undefined;

export function dfsMetadata(row) {
  const {path} = row;
  assert.equal(path,dfsPath);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.flags,["module","async"],path);
  assert.deepEqual(row.features,["dynamic-import"],path);
  assert.deepEqual(row.modes,["module"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js"],path);
}

export function dfsResults(test,entry,requests,modules,opened,replies) {
  const {path} = test;
  const [first,second] = test.dependencies.map(d => d.specifier);
  assert.equal(test.dependencies.length,2,path);
  assert.deepEqual(entry.moduleRequests.map(r => r.specifier),[first,second],path);
  assert.deepEqual(requests,[second],path);
  assert.deepEqual([...opened],[first,second],path);
  assert.equal(modules.size,3,path);
  for (const dep of [first,second]) {
    const m = modules.get(dep);
    assert.equal(m.status,"evaluated",path);
    assert.deepEqual(m.moduleRequests.map(r => r.specifier),[entry.identifier],path);
  }
  assert.equal(replies.length,1,path);
  assert.equal(replies[0].from,modules.get(first),path);
  assert.equal(replies[0].child,modules.get(second),path);
  assert.ok(!("then" in replies[0].child.namespace),path);
  assert.ok(Object.hasOwn(entry.namespace.evaluated,"order"),path);
  assert.ok(Array.isArray(entry.namespace.evaluated.order),path);
  assert.equal(entry.namespace.evaluated.order.length,2,path);
}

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
