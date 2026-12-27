// The two generator clients may interleave. They use the same three
// module records, while their import promises and pending pulls differ.
import assert from "node:assert/strict";
import { clockPath, clockProfile, validateClock, clockResults, clockAssertions } from "./import-clock.mjs";
import { receiverPath, receiverProfile, validateReceiver, receiverResults, receiverAssertions } from "./import-this.mjs";
import { updatePath, updateTargets, updateAssertions, updateResults } from "./import-update.mjs";
import { evalPath, evalTarget, evaluatedLoad, indirectPath, indirectTargets, indirectLoad, indirectAssertions } from "./import-indirect.mjs";
import { errorPath, errorTarget, cachedFailure, rejectionAssertions } from "./import-errored.mjs";
import { types } from "node:util";
import { Script } from "node:vm";
import { setImmediate } from "node:timers/promises";

const stem = "for-await-resolution-and-error";
const clients = new Map([
  ["","asyncDynamicForAwait"],["-agen","asyncDynamicForAwaitGenerator"],
  ["-agen-yield","asyncDynamicYieldPair"],
].map(([s,p]) => ["test/language/expressions/dynamic-import/" + stem + s + ".js",p]));
clients.set(receiverPath,receiverProfile);
clients.set(clockPath,clockProfile);
clients.set(updatePath,"asyncDynamicUpdate");
clients.set(evalPath,"asyncDynamicEval");
clients.set(indirectPath,"asyncDynamicIndirect");
clients.set(errorPath,"asyncDynamicErrored");
clients.set("test/language/expressions/dynamic-import/custom-primitive.js","asyncDynamicCoerce");
const conversions = ["./custom-tostring_FIXTURE.js","./custom-valueof_FIXTURE.js"];
const sources = ["a","b","poisoned"].map(s => "./" + stem + "-" + s + "_FIXTURE.js");
export const streamProfiles = Object.freeze([...clients.values()]);
export const streamProfile = path => clients.get(path);

export function validateStream(row,profile,deps) {
  const { path } = row;
  assert.ok(streamProfiles.includes(profile),path);
  assert.equal(streamProfile(path),profile,path);
  if (profile === clockProfile) return validateClock(row,deps);
  if (profile === receiverProfile) return validateReceiver(row,deps);
  const loop = profile === "asyncDynamicForAwait", pair = profile === "asyncDynamicYieldPair";
  const errored = profile === "asyncDynamicErrored", coerce = profile === "asyncDynamicCoerce";
  const update = profile === "asyncDynamicUpdate";
  const helper = loop ? "compareArray.js" : "asyncHelpers.js";
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,["async"],["sloppy","strict"]],path);
  if (profile === "asyncDynamicIndirect" || profile === "asyncDynamicEval") {
    const directEval = profile === "asyncDynamicEval";
    assert.deepEqual(row.features,["dynamic-import"],path);
    assert.deepEqual(row.includes,[],path);
    assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js"],path);
    if (deps !== undefined) assert.deepEqual(deps.map(d => d.specifier),directEval ? [evalTarget] : indirectTargets,path);
    return { indirect:!directEval, directEval, same:directEval ? 6 : 4 };
  }
  assert.deepEqual(row.features,loop || errored || coerce || update ? ["dynamic-import"] : ["dynamic-import","async-iteration"],path);
  assert.deepEqual(row.includes,[helper],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js",helper],path);
  const targets = update ? updateTargets : errored ? [errorTarget] : coerce ? conversions : sources;
  if (deps !== undefined) assert.deepEqual(deps.map(d => d.specifier),targets,path);
  if (update) return { update,helper,same:3 };
  if (coerce) return { coerce,helper,same: 4 };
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

// Each namespace has one of the two ordinary conversion methods. The
// missing one cannot be supplied by a prototype or by @@toPrimitive.
function conversionResults(path,requests,modules,evaluations,replies) {
  assert.deepEqual(requests,conversions,path);
  assert.deepEqual([...modules.keys()],conversions,path);
  assert.equal(evaluations.size,2,path);
  assert.equal(replies.length,2,path);
  for (const [i,name] of conversions.entries()) {
    const child = modules.get(name);
    assert.ok(evaluations.has(child),path);
    assert.equal(child.moduleRequests.length,0,path);
    assert.equal(child.status,"evaluated",path);
    const ns = child.namespace, key = i === 0 ? "toString" : "valueOf";
    assert.ok(types.isModuleNamespaceObject(ns),path);
    assert.equal(Object.getPrototypeOf(ns),null,path);
    assert.deepEqual(Object.getOwnPropertyNames(ns),[key],path);
    assert.ok(!(Symbol.toPrimitive in ns),path);
    assert.equal(typeof ns[key],"function",path);
    assert.equal(ns[key].length,0,path);
    assert.equal(replies[i].name,name,path);
    assert.equal(replies[i].failed,false,path);
    assert.equal(replies[i].result,ns,path);
  }
  assert.notEqual(replies[0].result,replies[1].result,path);
}

export function streamResults(test,requests,modules,evaluations,replies,referrers) {
  const { path, stream } = test;
  if (stream.clock) return clockResults(path,requests,modules,evaluations,replies,referrers);
  if (stream.receiver) return receiverResults(path,requests,modules,evaluations,replies,referrers);
  if (stream.update) return updateResults(path,requests,modules,evaluations,replies,referrers);
  if (stream.directEval) return evaluatedLoad(path,requests,modules,evaluations,replies);
  if (stream.indirect) return indirectLoad(path,requests,modules,evaluations,replies,referrers);
  if (stream.coerce) return conversionResults(path,requests,modules,evaluations,replies);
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

export function streamAssertions(ctx,test,timeline) {
  if (test.stream.clock) return clockAssertions(ctx,test.path,timeline);
  if (test.stream.receiver) return receiverAssertions(ctx,test.path,timeline);
  if (test.stream.update) return updateAssertions(ctx,test.path,timeline);
  if (test.stream.indirect || test.stream.directEval) return indirectAssertions(ctx,test);
  if (test.stream.errored) return rejectionAssertions(ctx,test);
  const { path, stream: { loop,pair } } = test;
  const actual = [], expected = test.stream.coerce ? ["1612",1612,42,"42"] : loop ? [[42,39],"foo"]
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
