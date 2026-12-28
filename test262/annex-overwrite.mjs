import { alternate, expectData, ordinary } from "./annex-eval-common.mjs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-existing-global-update.js",{"sha256":"c2d12ce4813e4ae0d1b110d6fac12336f4b02b5942fc4828833f3f243bc6bc63","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-existing-global-update.js",{"sha256":"04e8ccb6e05e9f228164c37bd7c57e19711cbc6357fee2a8d5af4ecbdf0dbf9a","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-existing-global-update.js",{"sha256":"4ebc1fab8e3a085c3e7d7b738f1f661c8c4c6e8a47133dd49508bb6b7c5b4b46","alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-existing-global-update.js",{"sha256":"0ceb1f2e19b019c8eedfcb6c287b8a36540cbd9b55fd8debc9e80169c0a0a5ba","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-existing-global-update.js",{"sha256":"bdba7afc36caa66bdc8f1dd498b5737ca5efa3d42295dca67e0a26c5cd9e582c","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-existing-global-update.js",{"sha256":"c07928561cd06760c3a027c623d4fbae2670ef72e0c7d977f75d1d4872213d06","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-existing-global-update.js",{"sha256":"b738cfc388bfb049c53271d2debbeac9e507118aa360ee004074328f02851bb5","alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-existing-global-update.js",{"sha256":"fbdd4826c310cc1f3c39f42e3979ed5204d9c57929c81ac0bcb14eaa183e3005","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-existing-global-update.js",{"sha256":"9ef9f67d47111ad68e4844ae7188e57d0e529255bba39152d61224cc4df36fce","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-existing-global-update.js",{"sha256":"4353170c681e6ab85638e3b65e9578e087a053274487ce7b6b9a92c471886449","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-existing-global-update.js",{"sha256":"8312020ccb15169ca453c49d846f795f2c7dfbede910c3b629e82ac5430a9bd6","alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-existing-global-update.js",{"sha256":"634d075ba01955eec3c5918f5f56476008cd11a23b7291ae02ccb6032d3593e2","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-existing-global-update.js",{"sha256":"5862e82d1fab142c353b9335fb094ecac0dba5296cc94ada5400ffb95c55c11b","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-existing-global-update.js",{"sha256":"615591cfcb0c599f9379bb7c1a81fc6cda49ac5e47e512351873556a8209bee0","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-existing-global-update.js",{"sha256":"8c3353ecc912c3cf08b6bb7ceaf94598ac15371c0a45c8e82adcee47700cbf65","alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-existing-global-update.js",{"sha256":"8e2983beb356f356ba356ca70c365a67ad2a7b54c3f17f980aefc596a4c2d0e1","alternate":false}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["fnGlobalObject.js","c1cdfdd80333c70a2567377331788555c10fefc50c4cb0c573170baa8864ac1a"],
]);

const sameList = (a,b) => Array.isArray(a) && a.length === b.length &&
  b.every((x,i) => a[i] === x);
const checked = new WeakSet();
const hash = text => createHash("sha256").update(text).digest("hex");

export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  return profile === "annexOverwrite" && spec !== undefined &&
    row.phase === "positive" && row.type === null && row.sha256 === spec.sha256 &&
    sameList(row.flags,["generated","noStrict"]) && sameList(row.includes,["fnGlobalObject.js"]) &&
    sameList(row.modes,["sloppy"]) && sameList(row.harness,[...helpers.keys()]);
}

export function verifyEval(row,profile,harness) {
  if (profile !== "annexOverwrite") return false;
  assert.ok(permitsEval(row,profile),row.path);
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(hash(text),digest,name);
  }
  checked.add(row);
  return true;
}


export const observer = makeObserver(cases,(ctx,row,mode) => {
  const {path} = row;
  const spec = cases.get(path);
  assert.equal(mode,"sloppy",path);
  assert.ok(checked.has(row) && permitsEval(row,"annexOverwrite"),path);
  const evaluator = ctx.eval;
  const fnProto = ctx.Function.prototype, objectProto = ctx.Object.prototype;
  const global = ctx.__globalObject;
  assert.equal(global,ctx.globalThis,path);
  assert.equal("f" in global,false,path);
  assert.equal("_f" in global,false,path);
  const clean = noFailure(ctx,path);
  let reads = 0;
  ctx.fnGlobalObject = new Proxy(ctx.fnGlobalObject,{
    apply(fn,receiver,args) {
      assert.equal(args.length,0,path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,global,path);
      reads++;
      return result;
    }
  });
  const complete = sameChecks(ctx,path,[
    ["function","function"],["function declaration","function declaration"]
  ]);
  let old;
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,receiver,args) {
      assert.equal(reads,1,path);
      assert.equal(old,undefined,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],global,path);
      assert.equal(args[1],"f",path);
      old = args[2].value;
      assert.equal(typeof old,"function",path);
      assert.equal(Object.getPrototypeOf(old),fnProto,path);
      expectData(path,old,"name","value",false,false,true);
      expectData(path,old,"length",0,false,false,true);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,global,path);
      expectData(path,global,"f",old,true,true,false);
      return result;
    }
  });
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evaluator,path);
    assert.equal(reads,1,path);
    assert.equal(typeof old,"function",path);
    assert.notEqual(global.f,old,path);
    assert.notEqual(global.f.prototype,old.prototype,path);
    expectData(path,global,"f",global.f,true,true,false);
    ordinary(path,global.f,fnProto,objectProto);
    alternate(path,global,spec.alternate);
  };
});
