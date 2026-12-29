import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const path = "test/built-ins/Date/S15.9.2.1_A2.js";
const digest = "62022039623945eb0238f9f7791bc1202ebfbf89cc7955658a535d4a33c37592";
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

export function validateClockPair(row,profile) {
  assert.equal(profile,"dateClockPair");
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[],[...helpers.keys()]],path);
}

function realm(harness) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const name of helpers.keys()) {
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

// Keep every conversion and assertion native. The deterministic contrast
// varies only the separation between the two clock samples in a pair.
function contrast(script,harness,delta) {
  const ctx = realm(harness), D = ctx.Date;
  const calls = [], parsed = [];
  const first = new D(0).toString(), second = new D(delta).toString();
  assert.equal(D.parse(first),0,path);
  assert.equal(D.parse(second),delta,path);
  const original = D.parse;
  D.parse = function(value) {
    const result = Reflect.apply(original,D,[value]);
    parsed.push(result);
    return result;
  };
  let next = "apply";
  ctx.Date = new Proxy(D,{
    apply(target,self,args) {
      assert.equal(next,"apply",path);
      next = "construct";
      // Proxy argument lists may belong to the script's realm.
      calls.push(Array.from(args));
      return first;
    },
    construct(target,args,newTarget) {
      assert.equal(next,"construct",path);
      assert.equal(args.length,0,path);
      next = "apply";
      return Reflect.construct(target,[delta],newTarget);
    }
  });
  if (delta === 2000) {
    assert.throws(()=>script.runInContext(ctx,{timeout:1000}),
      e => Object.getPrototypeOf(e) === ctx.Test262Error.prototype && e.message.includes("isEqual(Date()"),path);
    assert.deepEqual(calls,[[]],path);
  } else {
    script.runInContext(ctx,{timeout:1000});
    assert.deepEqual(calls.map(args=>args.length),[0,1,2,3,4,4,5,6,7,1,1,1,1,1],path);
    assert.deepEqual(calls.slice(-5),[[NaN],[Infinity],[-Infinity],[undefined],[null]],path);
  }
  assert.equal(next,"apply",path);
  assert.deepEqual(parsed,delta === 0 ? [] : calls.flatMap(()=>[0,delta]),path);
}

export function observeClockPair({row,source,profile},harness) {
  validateClockPair(row,profile);
  assert.equal(sha256(source),digest,path);
  assert.equal(Intl.DateTimeFormat("en").resolvedOptions().timeZone,"UTC",path);
  for (const [name,hash] of helpers) assert.equal(sha256(harness.get(name)),hash,name);
  for (const mode of row.modes) {
    const script = new Script((mode === "strict" ? '"use strict";\n' : "")+source,{filename:path});
    script.runInContext(realm(harness),{timeout:1000});
    for (const delta of [0,1000,2000]) contrast(script,harness,delta);
  }
  return row.modes.length;
}
