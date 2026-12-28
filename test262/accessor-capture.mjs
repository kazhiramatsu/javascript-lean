import assert from "node:assert/strict";
import { makeObserver,noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/object/accessor-name-computed.js",{sha256:"9d4bbef81cc4b80f54cd9d79b3b62ddf5678b508ad19aa02dd8fff7c6c804f65",profile:"accessorCapture"}],
]);

function install(ctx,row) {
  const {path} = row;
  const clean = noFailure(ctx,path);
  for (const name of ["_", "stringSet", "obj"]) assert.equal(name in ctx,false,path);
  const fnProto = ctx.Function.prototype;
  const objProto = ctx.Object.prototype;
  const events = [];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      events.push({args:[...args],key:ctx._,cell:ctx.stringSet,obj:ctx.obj});
      return Reflect.apply(fn,receiver,args);
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(events.length,2,path);
    for (let i=0;i<events.length;i++) {
      const {args,key,cell,obj} = events[i];
      const expected = i === 0 ? "get string" : "set string";
      assert.equal(args.length,2,path);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      assert.equal(key,"string",path);
      assert.equal(cell,i === 0 ? undefined : "set string",path);
      assert.equal(obj,ctx.obj,path);
    }
    assert.equal(ctx._,"string",path);
    assert.equal(ctx.stringSet,"set string",path);
    const o = ctx.obj;
    assert.equal(Object.getPrototypeOf(o),objProto,path);
    const keys = Reflect.ownKeys(o);
    assert.equal(keys.length,1,path);
    assert.equal(keys[0],"string",path);
    const d = Object.getOwnPropertyDescriptor(o,"string");
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,true,path);
    assert.equal("value" in d,false,path);
    assert.notEqual(d.get,d.set,path);
    for (const [f,n] of [[d.get,0],[d.set,1]]) {
      assert.equal(Object.getPrototypeOf(f),fnProto,path);
      assert.equal(f.length,n,path);
    }
  };
}

export const accessorCapture = makeObserver(cases,install);
