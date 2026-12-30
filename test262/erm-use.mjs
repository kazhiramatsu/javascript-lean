import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { watchErmFailures } from "./erm-exceptions.mjs";

const cases = new Map([
  ["test/staging/explicit-resource-management/disposable-stack-use-and-dispose.js",{"sha256":"a16301024ae55ea392a91d2fdf13dad34f80443ed0951f8b528556d2ce5ff59d","kind":"use","probes":14,"profile":"ermUse"}],
]);


function monitor(ctx,{path},_mode,{probes}) {
  const proto = ctx.DisposableStack.prototype, hook = ctx.Symbol.dispose;
  const disposed = Object.getOwnPropertyDescriptor(proto,"disposed").get;
  const closed = x => Reflect.apply(disposed,x,[]);
  const events = [], stacks = [], resources = [], pushed = [], arrays = [];
  const thrown = [], failed = [], used = [], closedBy = [];
  const w = watchErmFailures(ctx,path,name=>events.push(name));
  function id(x) {
    assert.equal(Object.getPrototypeOf(x),proto,path);
    if (!stacks.includes(x)) stacks.push(x);
    return stacks.indexOf(x);
  }
  w.trap(ctx.Array.prototype,"push",(fn,x,args) => {
    const n = Reflect.apply(fn,x,args);
    assert.equal(args.length,1,path);
    pushed.push([x,n,args[0]]);
    events.push("push"+args[0]);
    return n;
  });
  w.trap(ctx.assert,"compareArray",(fn,x,args) => {
    const out = Reflect.apply(fn,x,args);
    assert.equal(args.length,2,path);
    arrays.push(args);
    events.push("compare");
    return out;
  });
  w.trap(proto,"use",(fn,x,args) => {
    const k = id(x);
    assert.equal(closed(x),false,path);
    assert.equal(args.length,1,path);
    const v = args[0];
    events.push("use"+k);
    used.push(v);
    // Probe the method selected by the original registration protocol.
    if (v !== null && typeof v === "object") {
      assert.equal(Object.getPrototypeOf(v),ctx.Object.prototype,path);
      assert.equal(v.value,1,path);
      resources.push(v);
      const d = Object.getOwnPropertyDescriptor(v,hook);
      assert.ok(d && d.enumerable && d.configurable && d.writable,path);
      if (typeof d.value === "function") w.trap(v,hook,(f,o,a) => {
        assert.equal(o,v,path);
        assert.equal(a.length,0,path);
        assert.equal(closed(x),true,path);
        events.push("callback"+k);
        try { return Reflect.apply(f,o,a); }
        catch (e) { thrown.push(e); throw e; }
      });
    }
    try {
      const out = Reflect.apply(fn,x,args);
      assert.equal(out,v,path);
      return out;
    } catch (e) {
      assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
      failed.push(e);
      throw e;
    }
  });
  w.trap(proto,"dispose",(fn,x,args) => {
    const k = id(x);
    assert.equal(args.length,0,path);
    events.push((closed(x)?"again":"close")+k);
    try {
      const out = Reflect.apply(fn,x,args);
      assert.equal(out,undefined,path);
      return out;
    } catch (e) { closedBy.push(e); throw e; }
    finally { assert.equal(closed(x),true,path); }
  });
  return result => {
    try {
      assert.equal(result,undefined,path);
      assert.deepEqual(events,[
        "push42","use0","push43","compare","push42","use1","push43","compare",
        "use2","TypeError","use3","close3","callback3","push42","compare",
        "use4","TypeError","use5","TypeError","use6","TypeError",
        "use7","close7","callback7","push42","again7","compare",
        "close8","ReferenceError","use9","close9","callback9","Test262Error",
        "use10","use10","close10","callback10","callback10","SuppressedError",
        "use11","use11","close11","callback11","callback11","instance","assert","same","same"
      ],path);
      assert.equal(Reflect.has(ctx,"disposable"),false,path);
      assert.equal(stacks.length,12,path);
      assert.deepEqual(stacks.map(closed),[
        false,false,false,true,false,false,false,true,true,true,true,true
      ],path);
      assert.equal(used.length,13,path);
      assert.deepEqual(used.slice(0,3),[null,undefined,42],path);
      assert.deepEqual(used.slice(4,7).map(v=>v[hook]),[null,undefined,42],path);
      assert.equal(new Set(resources).size,10,path);
      assert.equal(arrays.length,4,path);
      assert.equal(pushed.length,6,path);
      assert.equal(new Set(arrays.flatMap(a=>[...a])).size,8,path);
      for (const [k,[actual,expected]] of arrays.entries()) {
        const ns = k<2?[42,43]:[42];
        assert.deepEqual([...actual],ns,path);
        assert.deepEqual([...expected],ns,path);
        assert.deepEqual(pushed.filter(([x])=>x===actual).map(([,n,u])=>[n,u]),
          ns.map((u,i)=>[i+1,u]),path);
      }
      w.counts(7,1);
      assert.equal(probes,w.failed.length+w.truths.length+w.compared.length+arrays.length,path);
      assert.equal(failed.length,4,path);
      for (let i=0;i<4;i++) assert.equal(failed[i],w.failed[i],path);
      assert.equal(w.failed[5].message,"Symbol.dispose is throwing!",path);
      w.pair(0,w.failed[6],"The first Symbol.dispose is throwing!","The second Symbol.dispose is throwing!");
      const [a,b] = w.compared;
      assert.equal(thrown.length,5,path);
      assert.equal(closedBy.length,3,path);
      for (const [i,x] of [w.failed[5],b,a,b,a].entries()) assert.equal(thrown[i],x,path);
      for (const [i,x] of [w.failed[5],w.failed[6],w.wrappers[0]].entries()) assert.equal(closedBy[i],x,path);
    } finally { w.restore(); }
  };
}
export const ermUse = makeObserver(cases,monitor);
