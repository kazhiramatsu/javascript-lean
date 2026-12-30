import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/explicit-resource-management/exception-handling.js",{"sha256":"bdf537f186ab1749d2927d1c848aaa2c842dc9e6cfb249210c3a4c0284f3ae59","kind":"errors","probes":12,"profile":"ermExceptions"}],
]);

// Catch-body probes must refer to a newly generated SuppressedError,
// even when both underlying errors are shared with the first call.
export function watchErmFailures(ctx,path,signal) {
  const saved = [], failed = [], wrappers = [], compared = [], truths = [];
  function trap(o,k,apply) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    saved.push([o,k,d]);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,{apply})});
  }
  const ctor = ctx.SuppressedError, symbol = ctx.Symbol.hasInstance;
  const check = ctor[symbol];
  assert.equal(Object.hasOwn(ctor,symbol),false,path);
  Object.defineProperty(ctor,symbol,{configurable:true,value:function(e) {
    const yes = Reflect.apply(check,this,[e]);
    assert.equal(this,ctor,path);
    assert.equal(yes,true,path);
    wrappers.push(e);
    signal("instance");
    return yes;
  }});
  trap(ctx.assert,"throws",(fn,x,args) => {
    assert.equal(args.length,3,path);
    const [expected,call,msg] = args;
    const probe = new Proxy(call,{apply(f,o,a) {
      try { Reflect.apply(f,o,a); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),expected.prototype,path);
        assert.equal(e.constructor,expected,path);
        failed.push(e);
        signal(expected.name,e);
        throw e;
      }
      assert.fail(path);
    }});
    return Reflect.apply(fn,x,[expected,probe,msg]);
  });
  trap(ctx.assert,"sameValue",(fn,x,args) => {
    const out = Reflect.apply(fn,x,args);
    assert.equal(args.length,3,path);
    assert.equal(args[0],args[1],path);
    compared.push(args[0]);
    signal("same");
    return out;
  });
  trap(ctx,"assert",(fn,x,args) => {
    const out = Reflect.apply(fn,x,args);
    assert.equal(args[0],true,path);
    truths.push(args[0]);
    signal("assert");
    return out;
  });
  const own = (e,k,v) => {
    const d = Object.getOwnPropertyDescriptor(e,k);
    assert.ok(d && Object.hasOwn(d,"value"),path);
    assert.equal(d.value,v,path);
    assert.equal(d.writable,true,path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,true,path);
  };
  function pair(index,first,msg,prior) {
    const last = wrappers[index];
    assert.notEqual(first,last,path);
    const a = compared[2*index], b = compared[2*index+1];
    assert.notEqual(a,b,path);
    for (const [e,label] of [[a,msg],[b,prior]]) {
      assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
      assert.equal(e.message,label,path);
    }
    for (const wrapper of [first,last]) {
      assert.equal(Object.getPrototypeOf(wrapper),ctor.prototype,path);
      own(wrapper,"error",a);
      own(wrapper,"suppressed",b);
    }
  }
  function counts(n,m) {
    assert.equal(failed.length,n,path);
    assert.equal(truths.length,m,path);
    assert.equal(wrappers.length,m,path);
    assert.equal(compared.length,2*m,path);
    assert.equal(new Set([...failed,...wrappers,...compared]).size,n+3*m,path);
  }
  function restore() {
    for (const [o,k,d] of saved.reverse()) Object.defineProperty(o,k,d);
    delete ctor[symbol];
  }
  return {trap,failed,wrappers,compared,truths,pair,counts,restore};
}

function monitor(ctx,{path},_mode,{probes}) {
  const events = [];
  const w = watchErmFailures(ctx,path,name=>events.push(name));
  return result => {
    try {
      assert.equal(result,undefined,path);
      assert.deepEqual(events,[
        "Test262Error","Test262Error","Test262Error","TypeError",
        "SuppressedError","instance","assert","same","same",
        "SuppressedError","instance","assert","same","same"
      ],path);
      w.counts(6,2);
      assert.equal(w.failed.length+w.truths.length+w.compared.length,probes,path);
      const body = "User code is throwing!", close = "Symbol.dispose is throwing!";
      assert.deepEqual(w.failed.slice(0,3).map(e=>e.message),[body,body,close],path);
      w.pair(0,w.failed[4],close,body);
      w.pair(1,w.failed[5],"The first Symbol.dispose is throwing!","The second Symbol.dispose is throwing!");
    } finally { w.restore(); }
  };
}
export const ermExceptions = makeObserver(cases,monitor);
