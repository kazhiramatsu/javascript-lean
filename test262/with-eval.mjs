import { createHash } from "node:crypto";
import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/with/S12.10_A4_T1.js",{"sha256":"f07e55089148aba7b2541d25d599600fc989a82278e92a7f38934f70109321df","kind":"text","remove":false,"outer":1,"caught":false}],
  ["test/language/statements/with/S12.10_A4_T2.js",{"sha256":"1128b53b7e6e8b2145258eed8f6b0584b5c0df6264b9d2642a8be402ad1f07c0","kind":"number","remove":false,"outer":"a","caught":false}],
  ["test/language/statements/with/S12.10_A4_T3.js",{"sha256":"52d7e70fb92e08b6de70a08d6bf9bf238465581f837f3b01413c84f8d0e921c6","kind":"boolean","remove":false,"outer":"a","caught":false}],
  ["test/language/statements/with/S12.10_A4_T4.js",{"sha256":"91a1a373808469f70f75b31530436897078d86ff24d95cb41c905f6bc48fa664","kind":"record","remove":false,"outer":"a","caught":false}],
  ["test/language/statements/with/S12.10_A4_T5.js",{"sha256":"5251ccf103df24f3e0d7b244ce0ffbcc716389298bcc3bfa5439019e49820475","kind":"array","remove":false,"outer":"a","caught":false}],
  ["test/language/statements/with/S12.10_A4_T6.js",{"sha256":"a6191b5cce16ed6eef84464dcff1fab3636ac79598b806d3995360742b010949","kind":"method","remove":false,"outer":"a","caught":false}],
  ["test/language/statements/with/S12.10_A5_T1.js",{"sha256":"cefd7f41f238078757ca81c7b400bd0c325c9a443a0f9b47916535885510284d","kind":"text","remove":true,"outer":1,"caught":false}],
  ["test/language/statements/with/S12.10_A5_T2.js",{"sha256":"3b34235404b72a9296c9597bfe1647308d909859ebf8402c8d2e254ab627c763","kind":"number","remove":true,"outer":"a","caught":false}],
  ["test/language/statements/with/S12.10_A5_T3.js",{"sha256":"8a5c40a0f5283a55a556aeae785a639555212ca1ab6c7b105cb8bcce42da07c2","kind":"boolean","remove":true,"outer":"a","caught":false}],
  ["test/language/statements/with/S12.10_A5_T4.js",{"sha256":"fef4784ba9eaaafbb90ecb98bfff68545becff04257ac0f4011a9cc0ac267c52","kind":"record","remove":true,"outer":"a","caught":true}],
  ["test/language/statements/with/S12.10_A5_T5.js",{"sha256":"9e184ed563e673dfdf5fedd5f0d6a236699d8e5cb2b732c0691fafc676b7cad3","kind":"array","remove":true,"outer":"a","caught":true}],
  ["test/language/statements/with/S12.10_A5_T6.js",{"sha256":"cbcacfeaffeed1292b23bf6d571c1c1ae011fe76d120ac153cc74ff1c8d835de","kind":"method","remove":true,"outer":"a","caught":true}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  return profile === "withEval" && spec !== undefined &&
    spec.sha256 === row.sha256;
}

export function verifyEval(row,profile,harness) {
  if (profile !== "withEval") return false;
  assert.ok(permitsEval(row,profile),row.path);
  assert.deepEqual(row.flags,["noStrict"],row.path);
  assert.deepEqual(row.modes,["sloppy"],row.path);
  assert.deepEqual(row.includes,[],row.path);
  assert.deepEqual(row.harness,[...helpers.keys()],row.path);
  for (const [name,digest] of helpers) {
    assert.equal(createHash("sha256").update(harness.get(name)).digest("hex"),digest,name);
  }
  return true;
}

function fresh(holder,key,value,path) {
  const d = Object.getOwnPropertyDescriptor(holder,key);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.value,value,path);
  assert.equal(d.configurable,true,path);
  assert.equal(d.writable,true,path);
  assert.equal(d.enumerable,true,path);
}

export const observer = makeObserver(cases,(ctx,row,mode,spec) => {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.ok(permitsEval(row,"withEval"),path);
  for (const name of ["myObj","p1","del","x","e"]) assert.equal(name in ctx,false,path);
  const evaluator = ctx.eval;
  const objectProto = ctx.Object.prototype;
  const arrayProto = ctx.Array.prototype;
  const functionProto = ctx.Function.prototype;
  const clean = noFailure(ctx,path);
  return value => {
    clean();
    assert.equal(value,undefined,path);
    const holder = ctx.myObj;
    assert.equal(Object.getPrototypeOf(holder),objectProto,path);
    const expected = new Map([["myObj",holder]]);
    if (spec.caught) expected.set("x",1);
    bindings(ctx,path,["myObj","x","e","del"],expected);
    assert.equal(ctx.eval,evaluator,path);
    fresh(ctx,"p1",spec.outer,path);
    if (spec.remove) {
      assert.deepEqual(Reflect.ownKeys(holder),["del"],path);
      assert.equal("p1" in holder,false,path);
      fresh(holder,"del",true,path);
      return;
    }
    assert.deepEqual(Reflect.ownKeys(holder),["p1"],path);
    const final = holder.p1;
    fresh(holder,"p1",final,path);
    switch (spec.kind) {
      case "text": assert.equal(final,"b",path); break;
      case "number": assert.equal(final,2,path); break;
      case "boolean": assert.equal(final,false,path); break;
      case "record":
        assert.equal(Object.getPrototypeOf(final),objectProto,path);
        assert.deepEqual(Reflect.ownKeys(final),["b"],path);
        fresh(final,"b","hi",path);
        break;
      case "array":
        assert.equal(Array.isArray(final),true,path);
        assert.equal(Object.getPrototypeOf(final),arrayProto,path);
        assert.equal(final.length,3,path);
        for (let i=0;i<3;i++) fresh(final,String(i),3-i,path);
        break;
      case "method": {
        assert.equal(typeof final,"function",path);
        assert.equal(Object.getPrototypeOf(final),functionProto,path);
        assert.equal(final.length,0,path);
        assert.equal(final.name,"p1",path);
        // The approved body only returns a constant. Use the original
        // realm's method reference and the normal timeout for this probe.
        const result = new Script("myObj.p1()").runInContext(ctx,{timeout:1000});
        assert.equal(result,1,path);
        break;
      }
      default: assert.fail(path);
    }
  };
});
