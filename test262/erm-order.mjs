import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

export const ermOrderSite = path => cases.has(path);

const cases = new Map([
  ["test/staging/explicit-resource-management/async-disposable-stack-adopt.js",{"sha256":"093525d3299e299f78ab8c6d94128969389eef254b6f8d9ad964357ad2620f4f","kind":"adopt","probes":0,"profile":"asyncErmOrder"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-defer.js",{"sha256":"97cb7ab2e94bc32f2439b74a625a8581b0c800cb3a8941c61095bb1f2d47786d","kind":"defer","probes":0,"profile":"asyncErmOrder"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-dispose-on-disposed-stack.js",{"sha256":"8e00b269669ac1409823c675ad0c334aea6d230d4485a90b9b39bee77e42d150","kind":"moved","probes":1,"profile":"asyncErmOrder"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-dispose-sync-calls.js",{"sha256":"527f025ff2421d3552267a4e489496ba91723fbd855447e05ce7de23c7f61a35","kind":"overlap","probes":1,"profile":"asyncErmOrder"}],
  ["test/staging/explicit-resource-management/async-disposable-stack-dispose.js",{"sha256":"925a5d58b0418316adb576793221ac2a5dd21ec45ade5f0f29adb9087f54e19a","kind":"use","probes":0,"profile":"asyncErmOrder"}],
]);
export function ermOrderMetadata(row,profile,source) {
  if (profile !== "asyncErmOrder") return null;
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.flags,["async"],path);
  assert.deepEqual(row.includes,["asyncHelpers.js","compareArray.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js","compareArray.js"],path);
  return spec;
}

// Only the second VM wraps registration and disposal. Markers on the
// returned promises make settlement order observable without replacing
// the actual promises or inserting any extra work into the first run.
const install = new Script(`
  (() => {
    const proto = AsyncDisposableStack.prototype;
    const get = Object.getOwnPropertyDescriptor(proto,"disposed").get;
    const apply = Reflect.apply, push = Array.prototype.push;
    const then = Promise.prototype.then, key = Symbol.asyncDispose;
    const state = {events:[],register:[],dispose:[],checks:[],pushes:[],compared:[]};
    const append = (list,value) => apply(push,list,[value]);
    const event = label => append(state.events,label);
    const closed = x => apply(get,x,[]);
    const wrap = (obj,k,trap) => { obj[k] = new Proxy(obj[k],{apply:trap}); };
    let active;
    wrap(Array.prototype,"push",(fn,x,args) => {
      const len = apply(fn,x,args);
      if (active) append(state.pushes,{active,array:x,args,len});
      return len;
    });
    for (const k of ["adopt","defer","use"]) wrap(proto,k,(fn,x,args) => {
      const entry = {k,x,args,open:!closed(x),calls:[]};
      const watch = (callback,receiver,params) => {
        event("call"+entry.index);
        const call = {receiver,params};
        append(entry.calls,call);
        active = entry;
        try { return call.result = apply(callback,receiver,params); }
        finally { active = undefined; }
      };
      entry.index = state.register.length;
      append(state.register,entry);
      event(k);
      if (k === "use") wrap(args[0],key,watch);
      else wrap(args,k === "adopt" ? 1 : 0,watch);
      return entry.result = apply(fn,x,args);
    });
    wrap(proto,"move",(fn,x,args) => {
      event("move");
      const open = !closed(x);
      const target = apply(fn,x,args);
      state.move = {x,args,target,open,ended:closed(x),pending:!closed(target)};
      return target;
    });
    wrap(proto,"disposeAsync",(fn,x,args) => {
      const index = state.dispose.length;
      event("dispose"+index);
      const before = closed(x);
      const promise = apply(fn,x,args);
      const record = {promise,x,args,before,after:closed(x),values:[]};
      append(state.dispose,record);
      apply(then,promise,[v => { event("settled"+index); append(record.values,v); }]);
      return promise;
    });
    wrap(assert,"sameValue",(fn,x,args) => {
      event("same");
      append(state.checks,args);
      return apply(fn,x,args);
    });
    wrap(assert,"compareArray",(fn,x,args) => {
      event("compare");
      append(state.compared,{args,at:[...args[0]]});
      return apply(fn,x,args);
    });
    wrap(globalThis,"$DONE",(fn,x,args) => {
      event("done");
      return apply(fn,x,args);
    });
    return state;
  })()
`,{filename:"inspect-erm-order.js"});

export function monitorErmOrder(ctx,path) {
  const {kind} = cases.get(path);
  const s = install.runInContext(ctx,{timeout:1000});
  return result => {
    assert.equal(result,undefined,path);
    const twice = kind === "moved" || kind === "overlap";
    const kinds = twice ? ["use","use"] : kind === "use" ? ["use"] : [kind,"use",kind];
    const values = kinds.map((_,i) => 42+i).reverse();
    const order = twice ? kind === "moved" ?
      ["move","dispose0","call1","call0","settled0","same","dispose1","settled1","compare","done"] :
      ["dispose0","call1","same","dispose1","call0","settled1","compare","done","settled0"] :
      ["dispose0",...kinds.map((_,i) => "call"+i).reverse(),"settled0","compare","done"];
    assert.deepEqual([...s.events],[...kinds,...order],path);
    assert.equal(s.register.length,kinds.length,path);
    assert.equal(s.pushes.length,kinds.length,path);
    assert.equal(s.compared.length,1,path);
    const {args,at} = s.compared[0];
    assert.equal(args.length,2,path);
    assert.notEqual(args[0],args[1],path);
    for (const list of [at,args[0],args[1]]) {
      assert.ok(Array.isArray(list),path);
      assert.deepEqual([...list],values,path);
    }
    const receiver = s.register[0].x;
    for (const [i,k] of kinds.entries()) {
      const reg = s.register[i], pos = kinds.length - 1 - i;
      assert.equal(reg.x,receiver,path);
      assert.equal(reg.k,k,path);
      assert.equal(reg.open,true,path);
      assert.equal(reg.args.length,k === "adopt" ? 2 : 1,path);
      assert.equal(reg.result,k === "defer" ? undefined : reg.args[0],path);
      assert.equal(reg.calls.length,1,path);
      const {receiver:that,params,result:answer} = reg.calls[0];
      assert.equal(that,k === "use" ? reg.args[0] : undefined,path);
      assert.deepEqual([...params],k === "adopt" ? [42+i] : [],path);
      assert.equal(answer,k === "defer" ? pos+1 : undefined,path);
      if (k === "use") assert.equal(that.value,twice ? i+1 : 1,path);
      const pushed = s.pushes[pos];
      assert.equal(pushed.active,reg,path);
      assert.equal(pushed.array,args[0],path);
      assert.deepEqual([...pushed.args],[42+i],path);
      assert.equal(pushed.len,pos+1,path);
    }
    if (kind === "moved") {
      assert.equal(s.move.x,receiver,path);
      assert.equal(s.move.args.length,0,path);
      assert.notEqual(s.move.target,receiver,path);
      for (const b of [s.move.open,s.move.ended,s.move.pending]) assert.equal(b,true,path);
    } else assert.equal(s.move,undefined,path);
    assert.equal(s.checks.length,twice ? 1 : 0,path);
    if (twice) assert.deepEqual([...s.checks[0]],[true,true,"disposed should be true"],path);
    assert.equal(s.dispose.length,twice ? 2 : 1,path);
    if (twice) assert.notEqual(s.dispose[0].promise,s.dispose[1].promise,path);
    for (const [i,d] of s.dispose.entries()) {
      assert.ok(types.isPromise(d.promise),path);
      assert.equal(d.x,kind === "moved" ? s.move.target : receiver,path);
      assert.equal(d.args.length,0,path);
      assert.equal(d.before,i !== 0,path);
      assert.equal(d.after,true,path);
      assert.deepEqual([...d.values],[undefined],path);
    }
  };
}
