import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

export const ermFailureSite = path => cases.has(path);

const cases = new Map([
  ["test/staging/explicit-resource-management/async-disposable-stack-async-dispose-symbol-throws.js",{"sha256":"ddbd74688e2216d384e9bb8cd435e184e63d0eb1e2d75690c3747fb19d5a816a","kind":"once","probes":0,"profile":"asyncErmFailure"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-dispose-throws-suppressed-error.js",{"sha256":"25aea04730af07b7d340bea8569c9b0a80c7dacd2f1e31cd6af609c2ff8916c0","kind":"twice","probes":3,"profile":"asyncErmFailure"}],
]);
export function ermFailureMetadata(row,profile,source) {
  if (profile !== "asyncErmFailure") return null;
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.flags,["async"],path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],path);
  return spec;
}

// The original runs without the extra observers. All observation callbacks
// in the second realm use its native Promise and microtask queue.
const install = new Script(`
  (() => {
    const apply = Reflect.apply, then = Promise.prototype.then;
    const proto = AsyncDisposableStack.prototype;
    const disposed = Object.getOwnPropertyDescriptor(proto,"disposed").get;
    const key = Symbol.asyncDispose;
    const state = {events:[], resources:[], calls:[], runs:[], checks:[], instances:[],
                   expected:Test262Error, suppressed:SuppressedError};
    function wrap(obj,k,trap) {
      obj[k] = new Proxy(obj[k],{apply:trap});
    }
    const event = label => state.events.push(label);
    wrap(proto,"use",(fn,x,args) => {
      const index = state.resources.length;
      const obj = args[0];
      event("use"+index);
      wrap(obj,key,(f,receiver,argv) => {
        event("call"+index);
        try { return apply(f,receiver,argv); }
        catch (error) {
          state.calls.push({index,receiver,argv,error,closed:apply(disposed,x,[])});
          throw error;
        }
      });
      const result = apply(fn,x,args);
      state.resources.push({x,args,result,open:!apply(disposed,x,[])});
      return result;
    });
    wrap(proto,"disposeAsync",(fn,x,args) => {
      event("dispose");
      const before = apply(disposed,x,[]);
      const promise = apply(fn,x,args);
      event("returned");
      const run = {x,args,before,promise,after:apply(disposed,x,[])};
      state.runs.push(run);
      apply(then,promise,[()=>event("unexpected"),err => {
        event("rejected");
        run.error = err;
      }]);
      return promise;
    });
    wrap(assert,"throwsAsync",(fn,x,args) => {
      event("expect");
      state.ctor = args[0];
      state.message = args[2];
      state.arity = args.length;
      wrap(args,1,(f,receiver,argv) => {
        const promise = apply(f,receiver,argv);
        state.body = promise;
        apply(then,promise,[()=>event("unexpected"),err => {
          event("body");
          state.rejection = err;
        }]);
        return promise;
      });
      const checked = apply(fn,x,args);
      state.checked = checked;
      apply(then,checked,[value => { event("checked"); state.value = value; }]);
      return checked;
    });
    wrap(assert,"sameValue",(fn,x,args) => {
      event("same");
      state.checks.push(args);
      return apply(fn,x,args);
    });
    wrap(globalThis,"assert",(fn,x,args) => {
      event("instance");
      state.instances.push(args);
      return apply(fn,x,args);
    });
    wrap(globalThis,"$DONE",(fn,x,args) => {
      event("done");
      return apply(fn,x,args);
    });
    return state;
  })()
`,{filename:"inspect-erm-failure.js"});

export function monitorErmFailure(ctx,path) {
  const twice = cases.get(path).kind === "twice";
  const s = install.runInContext(ctx,{timeout:1000});
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual([...s.events],twice ?
      ["expect","use0","use1","dispose","call1","call0","returned","rejected","body","checked",
       "use2","use3","dispose","call3","call2","returned","rejected","instance","same","same","done"] :
      ["expect","use0","dispose","call0","returned","rejected","body","checked","done"],path);
    assert.equal(s.ctor,twice ? s.suppressed : s.expected,path);
    assert.equal(s.message,twice ? "An error was suppressed during disposal" :
      "Symbol.asyncDisposeispose is throwing!",path);
    assert.equal(s.arity,3,path);
    assert.ok(types.isPromise(s.body) && types.isPromise(s.checked),path);
    assert.notEqual(s.body,s.checked,path);
    assert.equal(s.value,undefined,path);
    assert.equal(s.runs.length,twice ? 2 : 1,path);
    assert.equal(s.rejection,s.runs[0].error,path);
    const n = twice ? 4 : 1;
    assert.equal(s.resources.length,n,path);
    assert.equal(s.calls.length,n,path);
    assert.equal(new Set(s.resources.map(r=>r.result)).size,n,path);
    for (const [i,run] of s.runs.entries()) {
      assert.equal(run.args.length,0,path);
      assert.equal(run.before,false,path);
      assert.equal(run.after,true,path);
      assert.ok(types.isPromise(run.promise),path);
      assert.notEqual(run.promise,s.body,path);
      assert.equal(Object.getPrototypeOf(run.error),s.ctor.prototype,path);
      assert.equal(run.error.constructor,s.ctor,path);
      for (let j=0; j<(twice ? 2 : 1); ++j) {
        const call = s.calls[2*i+j], reg = s.resources[call.index];
        assert.equal(reg.x,run.x,path);
        assert.equal(reg.args.length,1,path);
        assert.equal(reg.args[0],reg.result,path);
        assert.equal(reg.result.value,1,path);
        assert.equal(reg.open,true,path);
        assert.equal(call.receiver,reg.result,path);
        assert.equal(call.argv.length,0,path);
        assert.equal(call.closed,true,path);
        assert.equal(Object.getPrototypeOf(call.error),s.expected.prototype,path);
        assert.equal(call.error.message,twice ?
          (j ? "The first " : "The second ")+"Symbol.asyncDispose is throwing!" :
          "Symbol.asyncDispose is throwing!",path);
        if (!twice) {
          assert.equal(run.error,call.error,path);
          continue;
        }
        const data = Object.getOwnPropertyDescriptor(run.error,j ? "error" : "suppressed");
        assert.equal(data.value,call.error,path);
        assert.equal(data.writable,true,path);
        assert.equal(data.configurable,true,path);
        assert.equal(data.enumerable,false,path);
      }
    }
    if (twice) {
      assert.notEqual(s.runs[0].x,s.runs[1].x,path);
      assert.notEqual(s.runs[0].promise,s.runs[1].promise,path);
      assert.notEqual(s.runs[0].error,s.runs[1].error,path);
      assert.notEqual(s.calls[0].error,s.calls[1].error,path);
      assert.equal(s.calls[0].error,s.calls[2].error,path);
      assert.equal(s.calls[1].error,s.calls[3].error,path);
      assert.equal(s.instances.length,1,path);
      assert.deepEqual([...s.instances[0]],[true,"error is an instanceof SuppressedError"],path);
      assert.equal(s.checks.length,2,path);
      for (const [i,field] of ["error","suppressed"].entries()) {
        assert.equal(s.checks[i].length,3,path);
        assert.equal(s.checks[i][0],s.runs[1].error[field],path);
        assert.equal(s.checks[i][1],s.calls[1-i].error,path);
        assert.equal(s.checks[i][2],"error."+field,path);
      }
    }
  };
}
