import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/object/literal-property-name-bigint.js",{"sha256":"4c2f116dd9dbe808e46b767d80ad992a96336109efbb190c3533ca5a768fae4f","profile":"literalBigInt","kind":"bigint","probes":4}],
]);

function install(ctx,row,mode,spec) {
  const {path} = row;
  const probes = literalProbes(ctx,path);
  const objectPrototype = ctx.Object.prototype;
  const functionPrototype = ctx.Function.prototype;
  const message = "the property name must be the string representation of the numeric value.";
  function method(holder,enumerable) {
    const f = Object.getOwnPropertyDescriptor(holder,"1")?.value;
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),functionPrototype,path);
    expectData(path,holder,"1",f,true,enumerable,true);
    expectData(path,f,"name","1",false,false,true);
    expectData(path,f,"length",0,false,false,true);
    assert.equal(Object.hasOwn(f,"prototype"),false,path);
    return f;
  }
  return result => {
    assert.equal(result,undefined,path);
    for (const v of [true,"bar","baz","foo"]) probes.same(v,message);
    probes.finish(spec.probes);
    const [o,C,c,a] = new Script("[o,C,c,a]").runInContext(ctx,{timeout:1000});
    assert.equal(Object.getPrototypeOf(o),objectPrototype,path);
    assert.equal(Object.getPrototypeOf(C),functionPrototype,path);
    assert.equal(Object.getPrototypeOf(C.prototype),objectPrototype,path);
    expectData(path,C,"prototype",C.prototype,false,false,false);
    expectData(path,C.prototype,"constructor",C,true,false,true);
    assert.equal(Object.getPrototypeOf(c),C.prototype,path);
    assert.equal(Object.hasOwn(c,"1"),false,path);
    const own = method(o,true);
    const inherited = method(C.prototype,false);
    assert.notEqual(own,inherited,path);
    assert.equal(c["1"],inherited,path);
    assert.equal(a,"foo",path);
  };
}

export const literalBigInt = makeObserver(cases,install);
