import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, sameChecks, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/await/await-BindingIdentifier-in-global.js",{"sha256":"72b401f72957c32f450c0f62e736ce06ed5295f36069815a4e1975eaaaff294b","kind":"async","probes":1,"profile":"awaitName"}],
  ["test/language/expressions/await/await-in-global.js",{"sha256":"2ca438078065facb2f597eea04c29d9176ad35a25688ef8f306ed4228440fc55","kind":"var","probes":1,"profile":"awaitName"}],
  ["test/language/expressions/class/class-name-ident-await-escaped.js",{"sha256":"b78fe703bb67dae8b67e11dacb317284db68ab9f1f981a5a029376334262bb82","kind":"expression","probes":0,"profile":"awaitName"}],
  ["test/language/expressions/class/class-name-ident-await.js",{"sha256":"8103769122cc61b1b7f4180e8f6e64e8faba484683064dd0b91d8009d49e7f0a","kind":"expression","probes":0,"profile":"awaitName"}],
  ["test/language/statements/class/class-name-ident-await-escaped.js",{"sha256":"8c86184c402a0b024462786e6c595386c8f0fae8923f4c2fbc0157ed2c5412d4","kind":"declaration","probes":0,"profile":"awaitName"}],
  ["test/language/statements/class/class-name-ident-await.js",{"sha256":"1e63ad9d2984a04631cb5f0460cbb8d92cfa190280f88743de91f55ac9ac5612","kind":"declaration","probes":0,"profile":"awaitName"}],
]);


function monitor(ctx,{path},mode,{kind,probes}) {
  const read = code => new Script(code).runInContext(ctx,{timeout:1000});
  const pass = noFailure(ctx,path);
  const same = sameChecks(ctx,path,kind === "var" ? [[1,1]] : []);
  const proto = ctx.Function.prototype;
  const asyncProto = read("Object.getPrototypeOf(async function(){})");
  const objectProto = ctx.Object.prototype;
  let assertions = 0;
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,receiver,args) {
      assert.equal(kind,"async",path);
      assert.equal(assertions++,0,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],true,path);
      const value = Reflect.apply(fn,receiver,args);
      assert.equal(value,undefined,path);
      return value;
    }
  });
  const globals = Reflect.ownKeys(ctx);
  for (const k of ["await","C"]) assert.equal(k in ctx,false,path);
  return result => {
    pass();
    same();
    assert.equal(assertions,kind === "async" ? 1 : 0,path);
    assert.equal(result,!probes && mode === "strict" ? "use strict" : undefined,path);
    const name = kind === "expression" ? "C" : "await";
    const value = read(name);
    const actual = kind === "declaration" ? new Map() : new Map([[name,value]]);
    bindings(ctx,path,["await","C"],actual);
    const added = Reflect.ownKeys(ctx).filter(k => !globals.includes(k));
    assert.equal(added.length,actual.size,path);
    for (const k of added) assert.ok(actual.has(k),path);
    if (kind === "var") {
      assert.equal(value,1,path);
      return;
    }
    assert.equal(typeof value,"function",path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(value,"name"),
      {value:"await",writable:false,enumerable:false,configurable:true},path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(value,"length"),
      {value:0,writable:false,enumerable:false,configurable:true},path);
    if (kind === "async") {
      assert.equal(Object.getPrototypeOf(value),asyncProto,path);
      assert.equal(Object.getPrototypeOf(asyncProto),proto,path);
      assert.equal(Object.hasOwn(value,"prototype"),false,path);
      return;
    }
    if (kind === "expression") assert.equal(read("typeof await"),"undefined",path);
    assert.equal(Object.getPrototypeOf(value),proto,path);
    const obj = value.prototype;
    assert.equal(Object.getPrototypeOf(obj),objectProto,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(value,"prototype"),
      {value:obj,writable:false,enumerable:false,configurable:false},path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(obj,"constructor"),
      {value,writable:true,enumerable:false,configurable:true},path);
  };
}

export const awaitName = makeObserver(cases,monitor);
