import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropBasicNew.js",{"sha256":"b90c71f946dd538940addfea5ffd20068e8bf6586078a445d556948af8b5b9a8","kind":"both","probes":1,"profile":"smSuperSelect","variant":"construct"}],
  ["test/staging/sm/class/superPropProtoChanges.js",{"sha256":"a068871416f451e3fcd726a6f7f0ec65843f11ec8d90a190b247e1ee20fe4949","kind":"both","probes":2,"profile":"smSuperSelect","variant":"change"}],
]);

export const smSuperSelect = makeObserver(cases,(ctx,{path},mode,spec) => {
  const checks = [], events = [], changes = [];
  const original = ctx.Object.setPrototypeOf;
  ctx.Object.setPrototypeOf = new Proxy(original,{apply(fn,self,args) {
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,2,path);
    const [obj,newProto] = [args[0],args[1]];
    const previous = Object.getPrototypeOf(obj);
    const method = obj.test;
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,obj,path);
    assert.equal(Object.getPrototypeOf(obj),newProto,path);
    assert.equal(obj.test,method,path);
    changes.push({obj,previous,newProto,method});
    events.push("change");
    return result;
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    const r = Reflect.apply(fn,self,args);
    assert.equal(r,undefined,path);
    checks.push(args[0]);
    events.push("check");
    return r;
  }});
  return value => {
    ctx.Object.setPrototypeOf = original;
    assert.equal(value,undefined,path);
    assert.equal(checks.length,spec.probes,path);
    const get = k => new Script(k).runInContext(ctx,{timeout:1000});
    if (spec.variant === "construct") {
      assert.deepEqual(events,["check"],path);
      const base = get("Base"), mid = get("Mid"), derived = get("Derived"), d = get("d");
      assert.equal(Object.getPrototypeOf(derived),mid,path);
      assert.equal(Object.getPrototypeOf(mid),base,path);
      assert.equal(Object.getPrototypeOf(derived.prototype),mid.prototype,path);
      assert.equal(Object.getPrototypeOf(mid.prototype),base.prototype,path);
      assert.equal(Object.getPrototypeOf(d),derived.prototype,path);
      assert.equal(d.f,mid.prototype.f,path);
      assert.equal(d.constructor,derived,path);
      assert.notEqual(ctx.df,d,path);
      assert.equal(Object.getPrototypeOf(ctx.df),base.prototype,path);
      assert.equal(ctx.df.constructor,base,path);
      assert.equal(checks[0],base,path);
    } else {
      assert.equal(spec.variant,"change",path);
      assert.deepEqual(events,["check","change","check"],path);
      assert.deepEqual(checks,[false,true],path);
      const base = get("base"), derived = get("derived"), standin = get("standin");
      const {obj,previous,newProto,method} = changes[0];
      assert.equal(obj,derived.prototype,path);
      assert.equal(previous,base.prototype,path);
      assert.equal(newProto,standin,path);
      assert.equal(Object.getPrototypeOf(obj),standin,path);
      assert.equal(Object.getPrototypeOf(derived),base,path);
      assert.equal(obj.test,method,path);
      assert.equal(new Set([previous.test,method,standin.test]).size,3,path);
    }
  };
});
