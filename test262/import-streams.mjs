// The two generator clients may interleave. They use the same three
// module records, while their import promises and pending pulls differ.
import assert from "node:assert/strict";
import { errorPath, errorTarget, cachedFailure, rejectionAssertions } from "./import-errored.mjs";
import { types } from "node:util";
import { Script } from "node:vm";
import { setImmediate } from "node:timers/promises";

const stem = "for-await-resolution-and-error";
const clients = new Map([
  ["","asyncDynamicForAwait"],["-agen","asyncDynamicForAwaitGenerator"],
  ["-agen-yield","asyncDynamicYieldPair"],
].map(([s,p]) => ["test/language/expressions/dynamic-import/" + stem + s + ".js",p]));
clients.set(errorPath,"asyncDynamicErrored");
const sources = ["a","b","poisoned"].map(s => "./" + stem + "-" + s + "_FIXTURE.js");
export const streamProfiles = Object.freeze([...clients.values()]);
export const streamProfile = path => clients.get(path);

export function validateStream(row,profile,deps) {
  const { path } = row;
  assert.ok(streamProfiles.includes(profile),path);
  assert.equal(streamProfile(path),profile,path);
  const loop = profile === "asyncDynamicForAwait", pair = profile === "asyncDynamicYieldPair";
  const errored = profile === "asyncDynamicErrored";
  const helper = loop ? "compareArray.js" : "asyncHelpers.js";
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,["async"],["sloppy","strict"]],path);
  assert.deepEqual(row.features,loop || errored ? ["dynamic-import"] : ["dynamic-import","async-iteration"],path);
  assert.deepEqual(row.includes,[helper],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js",helper],path);
  if (deps !== undefined) assert.deepEqual(deps.map(d => d.specifier),errored ? [errorTarget] : sources,path);
  if (errored) return { errored,helper,same: 0 };
  return { loop,pair,helper,same: loop ? 1 : pair ? 6 : 3 };
}

// For identical streams, the prefix counts characterize the shuffles.
// A request for a given item needs an unmatched request for its predecessor.
export function streamOrder(stream,requests,path) {
  const indices = requests.map(s => sources.indexOf(s));
  if (!stream.pair) return assert.deepEqual(indices,stream.loop ? [0,1,2,0] : [0,1,2],path);
  const issued = [0,0,0];
  for (const i of indices) {
    assert.ok(i >= 0 && issued[i] < (i === 0 ? 2 : issued[i-1]),path);
    issued[i]++;
  }
  assert.deepEqual(issued,[2,2,2],path);
}

export function streamResults(test,requests,modules,evaluations,replies) {
  const { path, stream } = test;
  if (stream.errored) return cachedFailure(path,requests,modules,evaluations,replies);
  streamOrder(stream,requests,path);
  assert.deepEqual([...modules.keys()],sources,path);
  assert.equal(evaluations.size,3,path);
  assert.equal(replies.length,requests.length,path);
  for (const [i,name] of sources.entries()) {
    const child = modules.get(name);
    assert.ok(evaluations.has(child),path);
    assert.equal(child.moduleRequests.length,0,path);
    const sent = replies.filter(x => x.name === name);
    assert.equal(sent.length,requests.filter(x => x === name).length,path);
    if (i === 2) {
      assert.equal(child.status,"errored",path);
      assert.equal(child.error,"foo",path);
      for (const item of sent) {
        assert.equal(item.failed,true,path);
        assert.equal(item.result,child.error,path);
      }
    } else {
      assert.equal(child.status,"evaluated",path);
      assert.equal(child.namespace.x,i === 0 ? 42 : 39,path);
      assert.ok(!("then" in child.namespace),path);
      for (const item of sent) {
        assert.equal(item.failed,false,path);
        assert.equal(item.result,child.namespace,path);
      }
    }
  }
}

export function streamAssertions(ctx,test) {
  if (test.stream.errored) return rejectionAssertions(ctx,test);
  const { path, stream: { loop,pair } } = test;
  const actual = [], expected = loop ? [[42,39],"foo"]
    : pair ? [42,39,"foo",42,39,"foo"] : [42,39,"foo"];
  for (const key of loop ? ["sameValue","compareArray"] : ["sameValue"]) {
    ctx.assert[key] = new Proxy(ctx.assert[key],{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        const value = key === "compareArray" ? Array.from(args[0]) : args[0];
        const wanted = key === "compareArray" ? Array.from(args[1]) : args[1];
        assert.deepEqual(wanted,expected[actual.length],path);
        actual.push(value);
        return result;
      },
    });
  }
  return async result => {
    if (loop) {
      assert.ok(types.isPromise(result) && result instanceof ctx.Promise,path);
      assert.equal(await result,undefined,path);
      const consumed = new Script("r").runInContext(ctx,{timeout:1000});
      assert.ok(Array.isArray(consumed),path);
      assert.deepEqual(Array.from(consumed),[42,39],path);
    } else assert.equal(result,undefined,path);
    await setImmediate();
    assert.deepEqual(actual,expected,path);
  };
}
