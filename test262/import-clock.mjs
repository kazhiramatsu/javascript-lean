// This profile has a conditional theorem. Keep it out of unconditional
// counts. No source rewrite, Date replacement or synthetic timer is used.
import assert from "node:assert/strict";
import { setImmediate } from "node:timers/promises";
import { types } from "node:util";
import { Script } from "node:vm";

export const clockPath = "test/language/expressions/dynamic-import/await-import-evaluation.js";
export const clockProfile = "asyncDynamicClock";
const target = "./await-import-evaluation_FIXTURE.js";
const limit = 8640000000000000;
const valid = n => Number.isSafeInteger(n) && !Object.is(n,-0) && n >= 0 && n <= limit;

export function validateClock(row,deps) {
  const { path } = row;
  assert.equal(path,clockPath);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,["async"],["sloppy","strict"]],path);
  assert.deepEqual(row.features,["dynamic-import"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js"],path);
  if (deps !== undefined) assert.deepEqual(deps.map(d => d.specifier),[target],path);
  return { clock:true,same:0,conditional:true };
}

export function clockResults(path,requests,modules,evaluations,replies,referrers) {
  assert.equal(path,clockPath);
  assert.deepEqual(requests,[target],path);
  assert.equal(referrers.length,1,path);
  assert.ok(referrers[0] instanceof Script,path);
  assert.deepEqual([...modules.keys()],[target],path);
  const child = modules.get(target);
  assert.equal(child.status,"evaluated",path);
  assert.equal(evaluations.size,1,path);
  assert.ok(evaluations.has(child),path);
  assert.equal(child.moduleRequests.length,0,path);
  const ns = child.namespace;
  assert.ok(types.isModuleNamespaceObject(ns),path);
  assert.equal(Object.getPrototypeOf(ns),null,path);
  assert.deepEqual(Object.getOwnPropertyNames(ns),["time"],path);
  assert.ok(valid(ns.time) && ns.time > 100,path);
  assert.equal(replies.length,1,path);
  assert.equal(replies[0].name,target,path);
  assert.equal(replies[0].failed,false,path);
  assert.equal(replies[0].result,ns,path);
  return ns;
}

export function clockAssertions(ctx,path,{requests,replies}) {
  assert.equal(path,clockPath);
  assert.ok(!("startTime" in ctx) && !("endTime" in ctx),path);
  const date = ctx.Date, now = date.now;
  const checks = [], done = [];
  let start;
  ctx.$DONE = new Proxy(ctx.$DONE,{
    apply(fn,self,args) {
      done.push([args.length,args[0],checks.length]);
      return Reflect.apply(fn,self,args);
    },
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      checks.push([args.length,args[0],args[1],requests.length,replies.length]);
      return result;
    },
  });
  const verify = async (result,ns) => {
    assert.ok(types.isPromise(result),path);
    assert.equal(Object.getPrototypeOf(result),ctx.Promise.prototype,path);
    assert.equal(await result,undefined,path);
    await setImmediate();
    assert.equal(ctx.Date,date,path);
    assert.equal(ctx.Date.now,now,path);
    assert.equal(ctx.startTime,start,path);
    assert.ok(!("endTime" in ctx),path);
    assert.equal(checks.length,2,path);
    assert.equal(typeof checks[1][2],"string",path);
    // The second message deliberately spells '>' for an assertion of '<='.
    const parts = checks[1][2].split(" > ");
    assert.equal(parts.length,2,path);
    assert.match(parts[1],/^(?:0|[1-9][0-9]*)$/,path);
    const duration = Number(parts[1]);
    assert.ok(valid(duration) && duration <= limit - start,path);
    assert.ok(ns.time <= duration,path);
    assert.deepEqual(checks,[
      [2,true,ns.time+" > 100",1,1],
      [2,true,ns.time+" > "+duration,1,1],
    ],path);
    assert.deepEqual(done,[[1,undefined,2]],path);
  };
  verify.returned = () => {
    assert.deepEqual(requests,[target],path);
    assert.deepEqual(replies,[],path);
    assert.deepEqual(checks,[],path);
    assert.deepEqual(done,[],path);
    start = ctx.startTime;
    assert.ok(valid(start),path);
    assert.equal(ctx.Date.now,now,path);
  };
  return verify;
}
