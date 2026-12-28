import { Script } from "node:vm";
import { expectData, ordinary } from "./annex-eval-common.mjs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/eval-code/direct/block-decl-nostrict.js",{"sha256":"e6bfe5bc251612bdbeaa5dceeef9f2bd1bc843d05fbbea87c5b227196ee532f2","caught":false}],
  ["test/annexB/language/eval-code/direct/switch-case-decl-nostrict.js",{"sha256":"b94017eea21b77701634533c15045c4f9aadadd9bfee69d5d7000c0d286f8ef2","caught":false}],
  ["test/annexB/language/eval-code/direct/switch-dflt-decl-nostrict.js",{"sha256":"a98f2f0b90cddf31c31794d639d8cbf06b386a9bdfb01b317f69b0ec310d3a8f","caught":false}],
  ["test/annexB/language/eval-code/direct/var-env-lower-lex-catch-non-strict.js",{"sha256":"6fd82b986d436dc4b26ac632d381d9a4c0437b756ede75ce5595acdfa9cede57","caught":true}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

const sameList = (a,b) => Array.isArray(a) && a.length === b.length &&
  b.every((x,i) => a[i] === x);
const checked = new WeakSet();
const hash = text => createHash("sha256").update(text).digest("hex");

export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  return profile === "annexResolution" && spec !== undefined &&
    row.phase === "positive" && row.type === null && row.sha256 === spec.sha256 &&
    sameList(row.flags,["noStrict"]) && sameList(row.includes,[]) &&
    sameList(row.modes,["sloppy"]) && sameList(row.harness,[...helpers.keys()]);
}

export function verifyEval(row,profile,harness) {
  if (profile !== "annexResolution") return false;
  assert.ok(permitsEval(row,profile),row.path);
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(hash(text),digest,name);
  }
  checked.add(row);
  return true;
}


export const observer = makeObserver(cases,(ctx,row,mode,spec) => {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.ok(checked.has(row) && permitsEval(row,"annexResolution"),path);
  const evaluator = ctx.eval;
  const fnProto = ctx.Function.prototype, objectProto = ctx.Object.prototype;
  const sample = spec.caught
    ? new Script("(async function*(){})").runInContext(ctx,{timeout:1000}) : null;
  const parent = sample && Object.getPrototypeOf(sample);
  const instanceParent = sample && Object.getPrototypeOf(sample.prototype);
  for (const key of ["f","err","exception","_f"]) assert.equal(key in ctx,false,path);
  const clean = noFailure(ctx,path);
  const complete = sameChecks(ctx,path,spec.caught ? [] : [[undefined,undefined]]);
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evaluator,path);
    assert.equal("exception" in ctx,false,path);
    assert.equal("_f" in ctx,false,path);
    if (spec.caught) {
      assert.equal("f" in ctx,false,path);
      const fn = ctx.err;
      assert.equal(typeof fn,"function",path);
      expectData(path,ctx,"err",fn,true,true,true);
      assert.equal(Object.getPrototypeOf(fn),parent,path);
      expectData(path,fn,"name","err",false,false,true);
      expectData(path,fn,"length",0,false,false,true);
      expectData(path,fn,"prototype",fn.prototype,true,false,false);
      assert.equal(Object.getPrototypeOf(fn.prototype),instanceParent,path);
    } else {
      expectData(path,ctx,"err",undefined,true,true,false);
      expectData(path,ctx,"f",ctx.f,true,true,true);
      ordinary(path,ctx.f,fnProto,objectProto);
    }
  };
});
