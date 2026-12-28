import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/call/11.2.3-3_1.js",{"sha256":"7a3f537ecdb7144b75db03e4b800807c2f4e2c96747d37ec83a3f0dd295ad5a5","profile":"callMember","kind":"declaration","probes":2}],
  ["test/language/expressions/call/11.2.3-3_2.js",{"sha256":"e012fde4513bdbca924f94c135a5e46ad692b4b3ee5fc94e2bdc6e135bbe8483","profile":"callMember","kind":"expression","probes":2}],
  ["test/language/expressions/call/11.2.3-3_3.js",{"sha256":"458a70cdc07e4af13a90ace76fcdce294e7a4c19ce7fb36bb21743fdb211b5da","profile":"callMember","kind":"nested","probes":2}],
  ["test/language/expressions/call/11.2.3-3_4.js",{"sha256":"a4415ecc1f6430c75237c21cb52341855dd562992a8ddfd6396cbae9de04c19c","profile":"callMember","kind":"getterFirst","probes":4}],
  ["test/language/expressions/call/11.2.3-3_5.js",{"sha256":"4fd4a8c69a5b5074740ee5f60a0f29c679a583fc56a78834c7819fa6de653508","profile":"callMember","kind":"directEval","probes":2,"dynamic":true}],
  ["test/language/expressions/call/11.2.3-3_6.js",{"sha256":"604eb032535cfb6837a6ffde27a0bd62b64bceb2d5bc4f9d211e7723fa15823d","profile":"callMember","kind":"getDot","probes":3}],
  ["test/language/expressions/call/11.2.3-3_7.js",{"sha256":"8fba27a23e01626533b99c091c92923b875f37a46c7f737221d18419bc98750a","profile":"callMember","kind":"getString","probes":3}],
  ["test/language/expressions/call/11.2.3-3_8.js",{"sha256":"19cf9783a9ce52078bdf71d022ebd38ba47a495214bb99f494c6181476a4b9ad","profile":"callMemberSloppy","kind":"receiver","probes":2}],
]);

const profiles = new Map([
  ["callMember",{flags:[],modes:["sloppy","strict"]}],
  ["callMemberSloppy",{flags:["noStrict"],modes:["sloppy"]}],
]);
const {verifyEval,permitsEval,requireSource} = pinned(cases,profiles);
export {verifyEval,permitsEval};

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const k = spec.kind;
  const accessor = ["getterFirst","getDot","getString"].includes(k);
  const hasFoo = k !== "getDot" && k !== "getString";
  const hasObject = k !== "receiver";
  const expected = k !== "nested";
  const error = ctx.TypeError;
  const root = ctx.Object.prototype;
  const fn = ctx.Function.prototype;
  const evalBinding = ctx.eval;
  const probes = literalProbes(ctx,path);
  const finish = noFailure(ctx,path);
  function closure(f,name,n) {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),fn,path);
    expectData(path,f,"length",n,false,false,true);
    expectData(path,f,"name",name,false,false,true);
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evalBinding,path);
    probes.throws(error);
    if (hasFoo) {
      probes.same(expected,"fooCalled");
      expectData(path,ctx,"fooCalled",expected,true,true,false);
      expectData(path,ctx,"foo",ctx.foo,true,true,false);
      closure(ctx.foo,"foo",0);
    } else {
      assert.equal(Object.hasOwn(ctx,"foo"),false,path);
      assert.equal(Object.hasOwn(ctx,"fooCalled"),false,path);
    }
    if (hasObject) {
      const o = ctx.o;
      expectData(path,ctx,"o",o,true,true,false);
      assert.equal(Object.getPrototypeOf(o),root,path);
      assert.equal("foo" in o,false,path);
      if (accessor) {
        probes.same(true,"o.barGetter");
        probes.same(undefined,"o.barSetter");
        const d = Object.getOwnPropertyDescriptor(o,"bar");
        assert.ok(d && !d.enumerable && !d.configurable,path);
        closure(d.get,"get",0);
        closure(d.set,"set",1);
        assert.notEqual(d.get,d.set,path);
        expectData(path,o,"barGetter",true,true,true,true);
        assert.equal("barSetter" in o,false,path);
      } else {
        assert.equal("bar" in o,false,path);
        assert.equal(Reflect.ownKeys(o).length,0,path);
      }
    } else {
      assert.equal(mode,"sloppy",path);
      assert.equal("o" in ctx,false,path);
      assert.equal("bar" in ctx,false,path);
    }
    probes.finish(spec.probes);
    finish();
  };
}

export const callMember = makeObserver(select(cases,"callMember"),monitor);
export const callMemberSloppy = makeObserver(select(cases,"callMemberSloppy"),monitor);
