import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/eval-code/direct/script-decl-lex-no-collision.js",{"sha256":"0f330d5c718e741e5b17b1bc2238e97e29e4c0ad2dccb16b7f0f74480adb9462"}],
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
  return profile === "annexRealm" && spec !== undefined &&
    row.phase === "positive" && row.type === null && row.sha256 === spec.sha256 &&
    sameList(row.flags,[]) && sameList(row.includes,[]) &&
    sameList(row.modes,["sloppy","strict"]) && sameList(row.harness,[...helpers.keys()]);
}

export function verifyEval(row,profile,harness) {
  if (profile !== "annexRealm") return false;
  assert.ok(permitsEval(row,profile),row.path);
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(hash(text),digest,name);
  }
  checked.add(row);
  return true;
}


const name = "test262Fn";
const scriptText = "let test262Fn = 1;";

export const observer = makeObserver(cases,(ctx,row,mode) => {
  const {path} = row;
  assert.ok(checked.has(row) && permitsEval(row,"annexRealm"),path);
  assert.equal(name in ctx,false,path);
  assert.equal("$262" in ctx,false,path);
  const evaluator = ctx.eval;
  const fnProto = ctx.Function.prototype, objectProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const complete = sameChecks(ctx,path,[[1,1]]);
  const run = text => new Script(text,{filename:path+"#evalScript"})
    .runInContext(ctx,{timeout:1000});
  const api = Object.create(null);
  let calls = 0;
  let published;
  function globalSlot() {
    if (mode === "strict") assert.equal(name in ctx,false,path);
    else {
      assert.equal(typeof published,"function",path);
      expectData(path,ctx,name,published,true,true,true);
      assert.equal(Object.getPrototypeOf(published),fnProto,path);
      expectData(path,published,"name",name,false,false,true);
      expectData(path,published,"length",0,false,false,true);
      expectData(path,published,"prototype",published.prototype,true,false,false);
      assert.equal(Object.getPrototypeOf(published.prototype),objectProto,path);
      expectData(path,published.prototype,"constructor",published,true,false,true);
    }
  }
  const invoke = {
    evalScript(text) {
      assert.equal(this,api,path);
      assert.equal(calls++,0,path);
      assert.equal(arguments.length,1,path);
      assert.equal(text,scriptText,path);
      published = ctx[name];
      globalSlot();
      const output = run(scriptText);
      assert.equal(output,undefined,path);
      globalSlot();
      return output;
    }
  }.evalScript;
  Object.setPrototypeOf(invoke,null);
  Object.defineProperty(api,"evalScript",{value:Object.freeze(invoke)});
  Object.defineProperty(ctx,"$262",{value:Object.freeze(api),configurable:true});
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evaluator,path);
    assert.equal(calls,1,path);
    globalSlot();
    assert.equal(run(name),1,path);
  };
});
