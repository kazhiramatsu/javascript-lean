import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropOrdering.js",{"sha256":"0b5d0010120def624d5eea23b5e169cfd7ae5dbaa60ba1d5f1596d661041a019","kind":"both","probes":7,"profile":"smSuperSequence"}],
]);

const expected = [1,2,5,0,undefined,true,"Of course, of course!"];

export const smSuperSequence = makeObserver(cases,(ctx,{path},mode,spec) => {
  const events = [], values = [];
  let owner, base, getterReceiver;
  const originalSet = ctx.Object.setPrototypeOf;
  const originalDefine = ctx.Object.defineProperty;
  const finishThrows = observeClassThrows(ctx,path,[ctx.TypeError],
    () => events.push("try"));
  ctx.Object.setPrototypeOf = new Proxy(originalSet,{apply(fn,self,args) {
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,2,path);
    const target = args[0], to = args[1];
    if (!owner) {
      owner = target;
      base = Object.getPrototypeOf(owner);
      assert.equal(typeof base.method,"function",path);
    }
    assert.equal(target,owner,path);
    assert.equal(Object.getPrototypeOf(target),to === null ? base : null,path);
    assert.equal(to,to === null ? null : base,path);
    const got = Reflect.apply(fn,self,args);
    assert.equal(got,target,path);
    assert.equal(Object.getPrototypeOf(target),to,path);
    events.push(to === null ? "sever" : "reset");
    return got;
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],expected[values.length],path);
    assert.equal(args[1],args[0],path);
    assert.equal(Object.getPrototypeOf(owner),[0,2].includes(values.length) ? null : base,path);
    assert.equal(Object.hasOwn(base,"horse"),false,path);
    assert.equal(Object.hasOwn(base,"piggy"),false,path);
    assert.equal(typeof base.method,"function",path);
    const got = Reflect.apply(fn,self,args);
    assert.equal(got,undefined,path);
    values.push(args[0]);
    events.push("same");
    return got;
  }});
  ctx.Object.defineProperty = new Proxy(originalDefine,{apply(fn,self,args) {
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],base,path);
    const k = args[1], desc = args[2];
    assert.ok(k === "piggy" || k === "horse",path);
    assert.equal(Object.hasOwn(base,k),false,path);
    assert.equal(Object.hasOwn(base,"piggy"),false,path);
    assert.equal(desc.configurable,true,path);
    assert.equal(Object.hasOwn(desc,"get"),k === "horse",path);
    assert.equal(desc.set.name,"set",path);
    // The script never observes the accessor functions as values.
    // Preserve their this and arguments while counting actual invocations.
    const setter = new Proxy(desc.set,{apply(f,x,a) {
      events.push("unexpected-set");
      return Reflect.apply(f,x,a);
    }});
    const getter = k === "horse" ? new Proxy(desc.get,{apply(f,x,a) {
      assert.equal(a.length,0,path);
      assert.equal(Object.getPrototypeOf(x),owner,path);
      assert.equal(x.piggy,true,path);
      assert.equal(Object.hasOwn(x,"horse"),false,path);
      assert.equal(Object.getOwnPropertyDescriptor(base,"horse").get,getter,path);
      getterReceiver = x;
      const s = Reflect.apply(f,x,a);
      assert.equal(s,"Of course",path);
      events.push("get");
      return s;
    }}) : undefined;
    const watched = new Proxy(desc,{get(target,key,receiver) {
      if (key === "set") return setter;
      if (key === "get") return getter;
      return Reflect.get(target,key,receiver);
    }});
    const got = Reflect.apply(fn,self,[base,k,watched]);
    assert.equal(got,base,path);
    const d = Object.getOwnPropertyDescriptor(base,k);
    assert.equal(d.configurable,true,path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.get,getter,path);
    assert.equal(d.set,setter,path);
    events.push(k);
    return got;
  }});
  return result => {
    ctx.Object.setPrototypeOf = originalSet;
    ctx.Object.defineProperty = originalDefine;
    finishThrows();
    assert.equal(result,undefined,path);
    assert.equal(values.length,spec.probes,path);
    assert.deepEqual(values,expected,path);
    assert.deepEqual(events,["try","sever","reset","sever","same","reset","same","sever",
      "same","reset","same","same","piggy","horse","get","same","same"],path);
    const get = k => new Script(k).runInContext(ctx,{timeout:1000});
    const x = get("instance");
    assert.equal(x,getterReceiver,path);
    assert.equal(Object.getPrototypeOf(x),owner,path);
    assert.equal(owner,get("derived").prototype,path);
    assert.equal(base,get("base").prototype,path);
    assert.equal(Object.getPrototypeOf(owner),base,path);
    const own = {methodCalled:2,prop:5,prop1:0,piggy:true,horse:expected[6]};
    assert.deepEqual(Reflect.ownKeys(x),Object.keys(own),path);
    for (const [k,value] of Object.entries(own)) {
      assert.equal(Object.hasOwn(base,k),false,path);
      assert.equal(Object.hasOwn(owner,k),false,path);
      const d = Object.getOwnPropertyDescriptor(x,k);
      assert.equal(d.value,value,path);
      assert.ok(d.enumerable && d.configurable && d.writable,path);
    }
    assert.equal("prop2" in x,false,path);
  };
});
