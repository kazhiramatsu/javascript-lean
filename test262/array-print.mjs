// The legacy RegExp test stores a host function on its own Array
// constructor. The function must remain unused even in negative controls.
import assert from "node:assert/strict";
import { Script } from "node:vm";

export const arrayPrintPath = "test/built-ins/RegExp/prototype/Symbol.replace/coerce-global.js";

export function printMetadata(row,profile) {
  assert.equal(profile,"regExpGlobalPrint");
  assert.equal(row.path,arrayPrintPath);
  assert.equal(row.sha256,"6a86894c0a3e7a8ac9ea101ac6c93a9e660674fdfbd7c7c0f924023d92d1f336");
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Symbol.replace"],[],["assert.js","sta.js"]]);
}

export function arrayPrintHost(ctx) {
  assert.ok(!("print" in ctx) && !("print" in ctx.Array));
  const ctor = ctx.Array;
  const count = new Script(`(() => {
    let calls = 0;
    function print() { calls++; }
    Object.defineProperty(globalThis,"print",{value:print,writable:true,configurable:true});
    return () => calls;
  })()`).runInContext(ctx,{timeout:1000});
  const value = ctx.print;
  assert.equal(Object.getPrototypeOf(value),ctx.Function.prototype);
  return () => {
    assert.equal(count(),0,"unexpected print call");
    assert.equal(ctx.Array,ctor);
    assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"print"),
      {value,writable:true,enumerable:false,configurable:true});
    assert.deepEqual(Object.getOwnPropertyDescriptor(ctor,"print"),
      {value,writable:true,enumerable:true,configurable:true});
  };
}
