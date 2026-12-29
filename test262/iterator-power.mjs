import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";

export const iteratorPowerProfile = "iteratorPower";
const path = "test/staging/sm/Iterator/prototype/map/call-next-on-iterator-while-iterating.js";
const digest = "be1c8fe530c654c9789c7cbbcc57166c4822323e9d00ed5ae5b161c7af20278e";

export function validateIteratorPower(row,profile) {
  assert.equal(profile,iteratorPowerProfile);
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["iterator-helpers"],[],[...scripts.keys()]],path);
}

function run(mode,source,harness) {
  const fresh = () => scriptContext({codeGeneration:{strings:false,wasm:false}});
  const evaluate = (ctx,text,filename) => new Script(text,{filename}).runInContext(ctx,{timeout:1000});
  const directive = mode === "strict" ? '"use strict";\n' : "";
  const label = path + " [" + mode + "]";
  // A second realm checks the two observed power inputs without running
  // an extra iterator step on the original source or wrapping its mapper.
  const powers = evaluate(fresh(),directive + "[1,3].map(x => x ** 2)","iterator-power-values.js");
  assert.deepEqual(Array.from(powers),[1,9],label);

  const ctx = fresh();
  for (const [name,expected] of scripts) {
    const text = harness.get(name);
    assert.equal(sha256(text),expected,label);
    evaluate(ctx,text,name);
  }
  const next = evaluate(ctx,"Object.getPrototypeOf([].values()).next","iterator-power-next.js");
  assert.equal(evaluate(ctx,directive + source,path),undefined,label);
  const [iterator,items] = evaluate(ctx,"[iterator, items]","iterator-power-readback.js");
  assert.equal(Object.getPrototypeOf(items),ctx.Array.prototype,label);
  assert.deepEqual(Reflect.ownKeys(items),["0","1","2","3","length"],label);
  assert.equal(items.length,4,label);
  const values = [powers[0],2,powers[1],undefined];
  for (const [index,value] of values.entries()) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(items,index),
      {value,writable:true,enumerable:true,configurable:true},label);
  }
  const terminal = Reflect.apply(next,iterator,[]);
  assert.equal(terminal.done,true,label);
  assert.equal(terminal.value,undefined,label);
}

export function observeIteratorPower(selection,harness) {
  assert.ok(selection.length <= 1,"duplicate iterator power input");
  if (selection.length === 0) return 0;
  const [{row,profile,source}] = selection;
  validateIteratorPower(row,profile);
  assert.equal(sha256(source),digest,path);
  for (const mode of row.modes) run(mode,source,harness);
  return row.modes.length;
}
