import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

export const ermStateSite = path => cases.has(path);

const cases = new Map([
  ["test/staging/explicit-resource-management/async-disposable-stack-dispose-async-resolved-by-undefined.js",{"sha256":"58f8b911b94b15183d052a206b73cf49d6d5cbbbaf99bb7d0a8d862741aedd52","kind":"empty","probes":1,"profile":"asyncErmState"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-disposed-getter.js",{"sha256":"d63a3761fe0ab9ab34601deda12aca5740927278f6b8239cbdc70d3770b29be2","kind":"getter","probes":2,"profile":"asyncErmState"}],
]);
export function ermStateMetadata(row,profile,source) {
  if (profile !== "asyncErmState") return null;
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

const install = new Script(`
  (() => {
    const apply = Reflect.apply, then = Promise.prototype.then;
    const proto = AsyncDisposableStack.prototype;
    const descriptor = Object.getOwnPropertyDescriptor(proto,"disposed");
    const get = descriptor.get, key = Symbol.asyncDispose;
    const state = {events:[], uses:[], reads:[], calls:[], checks:[], results:[]};
    function wrap(obj,key,trap) {
      obj[key] = new Proxy(obj[key],{apply:trap});
    }
    const event = k => state.events.push(k);
    Object.defineProperty(proto,"disposed",{...descriptor,get:new Proxy(get,{apply(fn,x,args) {
      const value = apply(fn,x,args);
      event("read");
      state.reads.push({x,args,value});
      return value;
    }})});
    wrap(proto,"use",(fn,x,args) => {
      const [resource] = args;
      event("use");
      wrap(resource,key,(callback,receiver,rest) => {
        event("call");
        const answer = apply(callback,receiver,rest);
        state.calls.push({receiver,rest,answer,closed:apply(get,x,[])});
        return answer;
      });
      const result = apply(fn,x,args);
      state.uses.push({x,args,result,after:apply(get,x,[])});
      return result;
    });
    wrap(proto,"disposeAsync",(fn,x,args) => {
      event("dispose");
      const before = apply(get,x,[]);
      const promise = apply(fn,x,args);
      state.dispose = {x,args,promise,before,after:apply(get,x,[])};
      apply(then,promise,[v => {event("settled"); state.results.push(v);}]);
      return promise;
    });
    wrap(assert,"sameValue",(fn,x,args) => {
      event("same");
      state.checks.push(args);
      return apply(fn,x,args);
    });
    wrap(globalThis,"$DONE",(fn,x,args) => {
      event("done");
      return apply(fn,x,args);
    });
    return state;
  })()
`,{filename:"inspect-erm-state.js"});

export function monitorErmState(ctx,path) {
  const empty = cases.get(path).kind === "empty";
  const s = install.runInContext(ctx,{timeout:1000});
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual([...s.events],empty ? ["dispose","settled","same","done"] :
      ["use","dispose","call","settled","read","same","use","read","same","done"],path);
    assert.equal(s.dispose.args.length,0,path);
    assert.equal(s.dispose.before,false,path);
    assert.equal(s.dispose.after,true,path);
    assert.ok(types.isPromise(s.dispose.promise),path);
    assert.deepEqual([...s.results],[undefined],path);
    assert.equal(s.checks.length,empty ? 1 : 2,path);
    if (empty) {
      assert.deepEqual([...s.checks[0]],[undefined,undefined],path);
      return;
    }
    assert.equal(s.uses.length,2,path);
    assert.equal(s.reads.length,2,path);
    assert.notEqual(s.uses[0].x,s.uses[1].x,path);
    assert.notEqual(s.uses[0].result,s.uses[1].result,path);
    assert.equal(s.dispose.x,s.uses[0].x,path);
    for (const [i,entry] of s.uses.entries()) {
      const b = i === 0;
      assert.equal(entry.after,false,path);
      assert.equal(entry.args.length,1,path);
      assert.equal(entry.result,entry.args[0],path);
      assert.equal(entry.result.value,1,path);
      assert.equal(s.reads[i].x,entry.x,path);
      assert.equal(s.reads[i].args.length,0,path);
      assert.equal(s.reads[i].value,b,path);
      assert.deepEqual([...s.checks[i]],[b,b,"disposed should be "+b],path);
    }
    assert.equal(s.calls.length,1,path);
    assert.equal(s.calls[0].receiver,s.uses[0].result,path);
    assert.equal(s.calls[0].rest.length,0,path);
    assert.equal(s.calls[0].closed,true,path);
    assert.equal(s.calls[0].answer,42,path);
  };
}
