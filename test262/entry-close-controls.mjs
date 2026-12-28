// The 25.2.1 engine closes early even when IteratorStepValue itself
// fails. Keep that trace separate from positive Test262 coverage.
// The first execution runs exactly the text accepted or rejected by Lean.
// A second execution distinguishes a method lookup from one actual call.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";

const sequences = new Map([
  ["missing_next", ["next"]],
  ["primitive_result", ["next","advance"]],
  ["extra_close", ["next","advance"]],
  ["open_step", ["next","advance"]],
  ["bad_done", ["next","advance","done"]],
  ["bad_value", ["next","advance","done","value"]],
]);
const timeout = { timeout:1000 };

export function closeControl(file,id) {
  return sequences.has(id) && file === "Test262EntryFailure" + (id === "extra_close" ? "Wrong" : "Ordinary");
}

function instrument(ctx,id,log) {
  const Obj = new Script("Object").runInContext(ctx,timeout);
  const original = Obj.fromEntries;
  Obj.fromEntries = new Proxy(original,{
    apply(fn,receiver,args) {
      assert.equal(args.length,1,id);
      const [source] = args;
      const acquire = source[Symbol.iterator];
      source[Symbol.iterator] = function() {
        assert.equal(this,source,id);
        const iter = Reflect.apply(acquire,this,[]);
        const iterator = new Proxy(iter,{
          get(target,key,self) {
            assert.equal(iterator,self,id);
            log.push(key);
            const method = Reflect.get(target,key,self);
            if (typeof method !== "function") return method;
            return new Proxy(method,{
              apply(f,thisArg,xs) {
                assert.equal(iterator,thisArg,id);
                assert.equal(xs.length,0,id);
                log.push(key === "next" ? "advance" : "close");
                const result = Reflect.apply(f,thisArg,xs);
                if (key !== "next" || typeof result !== "object" || result === null) return result;
                return new Proxy(result,{
                  get(o,k,r) {
                    log.push(k);
                    return Reflect.get(o,k,r);
                  },
                });
              },
            });
          },
        });
        return iterator;
      };
      return Reflect.apply(fn,receiver,args);
    },
  });
}

export function compareEntryClose(harness,rows) {
  assert.deepEqual(rows.map(r=>r.id).sort(),[...sequences.keys()].sort());
  const same = rows.find(r=>r.id === "primitive_result").source;
  assert.equal(rows.find(r=>r.id === "extra_close").source,same.replace("assert(!seen","assert(seen"));
  let count = 0;
  for (const {id,source,valid} of rows) {
    assert.equal(valid,id === "extra_close" ? "false" : "true",id);
    for (const strict of [false,true]) {
      const script = new Script((strict ? '"use strict";\n' : "")+source,{filename:id});
      for (const trace of [false,true]) {
        const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
        for (const name of ["assert.js","sta.js"])
          new Script(harness.get(name),{filename:name}).runInContext(ctx,timeout);
        const log = [];
        if (trace) instrument(ctx,id,log);
        const run = () => script.runInContext(ctx,timeout);
        if (valid === "true") {
          const fault = ctx.Test262Error;
          assert.throws(run,e=>e?.constructor === fault && e instanceof fault && e.message === "visited",id);
        } else assert.doesNotThrow(run,id);
        assert.equal(ctx.seen,true,id);
        if (trace) assert.deepEqual(log,[...sequences.get(id),"return","close"],id);
      }
      count++;
    }
  }
  return count;
}
