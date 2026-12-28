import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/statements/labeled/function-declaration.js",{"sha256":"d0b59b52ca9f3db2d5519f7f7d18974cb0c50e739693c2c80d82e02ff625aed7","probes":0}],
]);


const slots = ["g","f","label","label1","label2"];

function data(path,obj,key,writable,configurable) {
  const d = Object.getOwnPropertyDescriptor(obj,key);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.writable,writable,path);
  assert.equal(d.configurable,configurable,path);
  return d.value;
}

export const observer = makeObserver(cases,(ctx,row,mode) => {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  const functionProto = ctx.Function.prototype;
  const objectProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  bindings(ctx,path,slots,new Map());
  return result => {
    assert.equal(result,undefined,path);
    clean();
    const globals = new Map([["g",ctx.g],["f",ctx.f]]);
    bindings(ctx,path,slots,globals);
    assert.notEqual(ctx.g,ctx.f,path);
    for (const [name,f] of globals) {
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),functionProto,path);
      assert.equal(data(path,f,"name",false,true),name,path);
      assert.equal(data(path,f,"length",false,true),0,path);
      const proto = data(path,f,"prototype",true,false);
      assert.equal(Object.getPrototypeOf(proto),objectProto,path);
      assert.equal(data(path,proto,"constructor",true,true),f,path);
    }
    assert.notEqual(ctx.g.prototype,ctx.f.prototype,path);
  };
});
