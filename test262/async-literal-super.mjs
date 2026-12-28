import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/object/method-definition/async-super-call-body.js",{"sha256":"67ea5e08143e3c0fe0a6df9da42a2742a571346358db156b81c40c4cf12b86ce","profile":"asyncLiteralSuper","kind":"body","probes":1}],
  ["test/language/expressions/object/method-definition/async-super-call-param.js",{"sha256":"fb17bc68a8ef23627d2d76a8bef832260505c58d31e59cdc6a4d9eec84fd8319","profile":"asyncLiteralSuper","kind":"parameter","probes":1}],
]);

export function literalSuperMetadata(row,profile,source) {
  if (profile !== "asyncLiteralSuper") return null;
  const spec = cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.equal(createHash("sha256").update(source).digest("hex"),spec.sha256,row.path);
  assert.deepEqual(row.flags,["async"],row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
  assert.deepEqual(row.includes,[],row.path);
  return spec;
}

export function monitorLiteralSuper(ctx,path) {
  const [O,F,A,P] = new Script(
    "[Object.prototype,Function.prototype,Object.getPrototypeOf(async function(){}),Promise.prototype]"
  ).runInContext(ctx,{timeout:1000});
  const events = [];
  function trace(obj,name) {
    obj[name] = new Proxy(obj[name],{
      apply(fn,self,args) {
        events.push({ name, args: [...args] });
        return Reflect.apply(fn,self,args);
      }
    });
  }
  trace(ctx.assert,"sameValue");
  trace(ctx,"$DONE");
  function method(obj,proto) {
    const d = Object.getOwnPropertyDescriptor(obj,"method");
    assert.equal(d.writable,true,path);
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,true,path);
    assert.equal(typeof d.value,"function",path);
    assert.equal(d.value.name,"method",path);
    assert.equal(d.value.length,0,path);
    assert.equal(Object.getPrototypeOf(d.value),proto,path);
    assert.equal(Object.hasOwn(d.value,"prototype"),false,path);
    return d.value;
  }
  return outcome => {
    assert.equal(Object.getPrototypeOf(outcome),P,path);
    assert.equal(Object.getPrototypeOf(ctx.sup),O,path);
    assert.equal(Object.getPrototypeOf(ctx.child),ctx.sup,path);
    assert.notEqual(method(ctx.sup,F),method(ctx.child,A),path);
    assert.equal(events.length,2,path);
    assert.equal(events[0].name,"sameValue",path);
    assert.equal(events[0].args.length,2,path);
    assert.equal(events[0].args[0],"sup",path);
    assert.equal(events[0].args[1],"sup",path);
    assert.equal(events[1].name,"$DONE",path);
    assert.equal(events[1].args.length,1,path);
    assert.equal(events[1].args[0],undefined,path);
  };
}
