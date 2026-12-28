import assert from "node:assert/strict";
import { expectData } from "./annex-eval-common.mjs";

// Compare realm arrays slot by slot. No user code is invoked by these checks.
export function frozenTemplate(label,arrayProto,site,cooked,raw=cooked) {
  assert.equal(raw.length,cooked.length,label);
  assert.ok(Array.isArray(site),label);
  const d = Object.getOwnPropertyDescriptor(site,"raw");
  assert.ok(d && Object.hasOwn(d,"value"),label);
  const spelling = d.value;
  assert.notEqual(site,spelling,label);
  expectData(label,site,"raw",spelling,false,false,false);
  for (const [array,expected] of [[site,cooked],[spelling,raw]]) {
    assert.ok(Array.isArray(array),label);
    assert.equal(Object.getPrototypeOf(array),arrayProto,label);
    assert.equal(Object.isFrozen(array),true,label);
    const keys = expected.map((_,i)=>String(i));
    keys.push("length");
    if (array === site) keys.push("raw");
    assert.deepEqual(Reflect.ownKeys(array),keys,label);
    expectData(label,array,"length",expected.length,false,false,false);
    expected.forEach((v,i)=>expectData(label,array,String(i),v,false,true,false));
  }
  return spelling;
}

export function identity(label,a,b,same) {
  assert.equal(a===b,same,label);
  assert.equal(a.raw===b.raw,same,label);
  assert.notEqual(a,b.raw,label);
  assert.notEqual(b,a.raw,label);
}
