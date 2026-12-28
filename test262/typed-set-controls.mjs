// Primitive inputs to %TypedArray%.prototype.set. Replay the four sources
// whose postconditions and counterexample are proved in Lean. The caller's
// roster and each individual write are observable, even on a failed case.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const timeout = {timeout:1000};
const samples = new Map([
  ["digits",["24",1]],
  ["stale",["24",1]],
  ["null",[null]],
  ["undef",[undefined]],
]);

function sources() {
  const text = readFileSync(new URL("../tests/Test262TypedSetPrimitiveTests.lean",import.meta.url),"utf8");
  const rows = [...text.matchAll(/^def (digits|stale|null|undef)Source : String := (".*")$/gm)];
  assert.equal(rows.length,samples.size);
  const cases = new Map(rows.map(([,id,s]) => [id,JSON.parse(s)]));
  assert.deepEqual([...cases.keys()].sort(),[...samples.keys()].sort());
  assert.equal(cases.get("stale"),cases.get("digits").replace("[0,2,4,0]","[0,0,0,0]"));
  return cases;
}

function watch(ctx,id) {
  const roster = factoryRoster(ctx,false,false,true);
  const proto = ctx.TypedArray.prototype, expected = samples.get(id);
  let count = 0;
  const seen = new Set();
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) {
      const visit = roster[count++];
      assert.ok(visit,id);
      assert.equal(Object.getPrototypeOf(self),visit.ctor.prototype,id);
      assert.ok(!seen.has(self),id);
      seen.add(self);
      assert.deepEqual(Array.from(args),expected,id);
      assert.deepEqual(Array.from(self),[0,0,0,0],id);
      if (expected.length === 2) {
        const value = Reflect.apply(fn,self,args);
        assert.equal(value,undefined,id);
        assert.deepEqual(Array.from(self),[0,2,4,0],id);
        return value;
      }
      try {
        Reflect.apply(fn,self,args);
      } catch (error) {
        assert.equal(error.constructor,ctx.TypeError,id);
        assert.deepEqual(Array.from(self),[0,0,0,0],id);
        throw error;
      }
      assert.fail(id);
    },
  });
  return () => assert.equal(count,id === "stale" ? 1 : roster.length,id);
}

export function comparePrimitiveSet(harness) {
  let count = 0;
  for (const [id,source] of sources()) {
    for (const strict of [false,true]) {
      const script = new Script((strict ? '"use strict";\n' : "") + source,{filename:id});
      for (const observe of [false,true]) {
        const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
        for (const name of ["assert.js","sta.js","testTypedArray.js","compareArray.js"])
          new Script(harness.get(name),{filename:name}).runInContext(ctx,timeout);
        const check = observe ? watch(ctx,id) : undefined;
        const run = () => script.runInContext(ctx,timeout);
        if (id === "stale") {
          assert.throws(run,e => e?.constructor === ctx.Test262Error &&
            e.message.startsWith("Actual [0, 2, 4, 0] and expected [0, 0, 0, 0] should have the same contents."),id);
        } else assert.doesNotThrow(run,id);
        check?.();
      }
      count++;
    }
  }
  return count;
}
