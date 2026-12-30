import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/explicit-resource-management/disposable-stack-adopt-and-defer.js",{"sha256":"4fe6bf4a0f8ba4426645c8f823fcdc2a49a87da540e16e3356f6da0bc9d39a19","kind":"defer","probes":6,"profile":"ermAdopt"}],
]);

function monitor(ctx,{path},_mode,{probes}) {
  const proto = ctx.DisposableStack.prototype;
  const disposed = Object.getOwnPropertyDescriptor(proto,"disposed").get;
  const closed = x => Reflect.apply(disposed,x,[]);
  const saved = [], calls = [], stacks = new Set(), held = [], writes = [];
  const noErrors = noFailure(ctx,path);
  let checks = 0, failed = 0, lastError = null;
  function trap(o,k,apply) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    saved.push([o,k,d]);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,{apply})});
  }
  trap(ctx.assert,"throws",(fn,x,args) => {
    const i = failed++, expected = [ctx.ReferenceError,ctx.TypeError,ctx.ReferenceError,ctx.TypeError][i];
    assert.equal(args[0],expected,path);
    assert.equal(args.length,3,path);
    let caught = false;
    if (i===0) {
      assert.equal(typeof ctx.TestDisposableStackAdoptOnDisposedStack,"function",path);
      assert.equal(Reflect.has(ctx,"TestDisposableStackUseOnDisposedStack"),false,path);
    }
    const probe = new Proxy(args[1],{apply(test,o,a) {
      try { Reflect.apply(test,o,a); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),expected.prototype,path);
        if (i===0) {
          assert.equal(stacks.size,0,path);
          assert.equal(lastError,null,path);
        } else assert.equal(e,lastError,path);
        caught = true;
        lastError = null;
        throw e;
      }
      assert.fail(path);
    }});
    const r = Reflect.apply(fn,x,[expected,probe,args[2]]);
    assert.equal(caught,true,path);
    calls.push("throws"+i);
    checks++;
    return r;
  });
  trap(ctx.Array.prototype,"push",(fn,x,args) => {
    const len = Reflect.apply(fn,x,args);
    writes.push({x,args,len});
    calls.push("push"+args[0]);
    return len;
  });
  for (const k of ["use","adopt","defer","dispose"]) trap(proto,k,(fn,x,args) => {
    stacks.add(x);
    const late = closed(x);
    calls.push(late ? k+"Closed" : k);
    assert.equal(args.length,k==="dispose"?0:k==="adopt"?2:1,path);
    const copy = [...args];
    if (k==="use") {
      const r = args[0];
      assert.equal(r.value,1,path);
      trap(r,ctx.Symbol.dispose,(code,o,a) => {
        assert.equal(r,o,path);
        assert.equal(a.length,0,path);
        calls.push("resource");
        return Reflect.apply(code,o,a);
      });
    }
    if (k==="adopt" || k==="defer") {
      const index = k==="adopt"?1:0;
      if (typeof copy[index]==="function") {
        const v = args[0];
        copy[index] = new Proxy(copy[index],{ apply(code,o,a) {
          assert.equal(late,false,path);
          assert.equal(closed(x),true,path);
          assert.equal(o,undefined,path);
          assert.deepEqual([...a],k==="adopt"?[v]:[],path);
          calls.push(k+"Callback");
          return Reflect.apply(code,o,a);
        }});
      } else {
        assert.equal(late,false,path);
        assert.deepEqual(copy,k==="adopt"?[42,43]:[42],path);
      }
    }
    let out;
    try { out = Reflect.apply(fn,x,copy); }
    catch (e) {
      assert.ok(k==="adopt" || k==="defer",path);
      assert.equal(Object.getPrototypeOf(e),late?ctx.ReferenceError.prototype:ctx.TypeError.prototype,path);
      assert.equal(closed(x),late,path);
      assert.equal(lastError,null,path);
      lastError = e;
      throw e;
    }
    assert.equal(out,k==="adopt" || k==="use"?args[0]:undefined,path);
    assert.equal(closed(x),k==="dispose",path);
    return out;
  });
  trap(ctx.assert,"compareArray",(fn,x,args) => {
    const r = Reflect.apply(fn,x,args);
    assert.equal(args.length,2,path);
    assert.notEqual(args[0],args[1],path);
    for (const a of args) assert.deepEqual([...a],[44,43,42],path);
    held.push(args[0]);
    checks++;
    calls.push("compare");
    return r;
  });
  return result => {
    try {
      noErrors();
      assert.equal(result,undefined,path);
      assert.equal(checks,probes,path);
      assert.equal(stacks.size,5,path);
      assert.equal(failed,4,path);
      assert.equal(lastError,null,path);
      assert.deepEqual(calls,[
        "throws0","adopt","throws1","adopt","use","adopt","dispose",
        "adoptCallback","push44","resource","push43","adoptCallback","push42","compare",
        "dispose","deferClosed","throws2","defer","throws3","defer","use","defer","dispose",
        "deferCallback","push44","resource","push43","deferCallback","push42","compare"
      ],path);
      assert.notEqual(held[0],held[1],path);
      assert.equal(writes.length,6,path);
      for (const [i,w] of writes.entries()) {
        assert.equal(w.x,held[Math.floor(i/3)],path);
        assert.equal(w.len,i%3+1,path);
        assert.deepEqual([...w.args],[44-i%3],path);
      }
    } finally {
      for (const [o,k,d] of saved.reverse()) Object.defineProperty(o,k,d);
    }
  };
}
export const ermAdopt = makeObserver(cases,monitor);
