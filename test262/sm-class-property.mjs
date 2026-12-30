import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/compPropDestr.js",{"sha256":"6dd729e0dee5627f659e1c4d551c8fc1cba2fc059c7198c09de1af0283b6db0f","kind":"binding","probes":1,"profile":"smClassProperty"}],
  ["test/staging/sm/class/staticMethods.js",{"sha256":"66e7fdaf1af67f72d7df4998f5a7c7fcc7dadc6b1dce9db2a1326937c8cc8318","kind":"method","probes":4,"profile":"smClassProperty"}],
]);

export const smClassProperty = makeObserver(cases,(ctx,{path},mode,spec) => {
  if (spec.kind === "binding") {
    const finish = sameChecks(ctx,path,[["bar","bar"]]);
    return output => {
      finish();
      assert.equal(output,undefined,path);
      assert.equal(ctx.key,"z",path);
      assert.equal(ctx.foo,"bar",path);
      assert.ok(Object.hasOwn(ctx,"key") && Object.hasOwn(ctx,"foo"),path);
    };
  }
  assert.equal(spec.kind,"method",path);
  const finish = sameChecks(ctx,path,[[1,1],[true,true],[0,0],[78,78]]);
  const F = ctx.Function.prototype;
  const bind = F.bind;
  let receiver, method, wrapped;
  F.bind = new Proxy(bind,{apply(fn,self,args) {
    if (self?.name !== "count") return Reflect.apply(fn,self,args);
    assert.equal(args.length,1,path);
    assert.equal(receiver,undefined,path);
    receiver = args[0];
    method = self;
    assert.equal(receiver.hits,77,path);
    assert.equal(Object.getPrototypeOf(receiver),ctx.Object.prototype,path);
    wrapped = Reflect.apply(fn,self,args);
    assert.equal(wrapped.name,"bound count",path);
    assert.equal(wrapped.length,0,path);
    assert.equal(Object.getPrototypeOf(wrapped),F,path);
    assert.equal(Object.hasOwn(wrapped,"prototype"),false,path);
    return wrapped;
  }});
  return output => {
    finish();
    assert.equal(output,undefined,path);
    const X = new Script("X").runInContext(ctx,{timeout:1000});
    assert.equal(typeof X,"function",path);
    assert.equal(typeof wrapped,"function",path);
    assert.notEqual(method,wrapped,path);
    assert.equal(method,X.count,path);
    assert.equal(Object.getPrototypeOf(method),F,path);
    assert.equal(Object.hasOwn(method,"prototype"),false,path);
    assert.equal(Object.hasOwn(X.prototype,"count"),false,path);
    const d = Object.getOwnPropertyDescriptor(X,"count");
    assert.equal(d.value,method,path);
    assert.ok(d.writable && !d.enumerable && d.configurable,path);
    assert.notEqual(receiver,X,path);
    assert.equal(X.hits,1,path);
    assert.equal(receiver.hits,78,path);
  };
});
