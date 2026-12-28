import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { alternate, expectData, ordinary } from "./annex-eval-common.mjs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-block-scoping.js",{"sha256":"5a8813b3816d452bd5d363a08e8fbb46d1080d175eb7f0fd36305ac018158bc3","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-block-scoping.js",{"sha256":"3d5262a64daf8be54f4025405bdba93c1906c1ed14006e53bfb41b398d483e7e","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-block-scoping.js",{"sha256":"1385b5f03bed8f99a21bb3245718b819b3d6a0804b902c434c83e5bb534a0bc3","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-block-scoping.js",{"sha256":"7d4302f46a14d18e816ac735ce3d35c63506da86f17247bdc71b26ef00bcb55b","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-block-scoping.js",{"sha256":"bc4d00a0c6a2cd269a37c6eac88e3a5774fbde482afcde83a723d274379b4fd4","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-block-scoping.js",{"sha256":"e1501d557eae29ae0433ea9412d6608d941d1d26d4bd7bff18f19174f4f8fc3a","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-block-scoping.js",{"sha256":"b7bb7275544721285524f79b8605682023509f81c5f84efcc5e6fc6e638dc744","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-block-scoping.js",{"sha256":"950a700be13e58fbce69f0c1f0d1971d26454c13483f61c8774d888431a8e791","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-block-scoping.js",{"sha256":"f995f5b4a66cbd6a8a20acafd90fd88e3de227f153ba27c9f3c4af7d7761cd71","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-block-scoping.js",{"sha256":"5bba48e096b7a96d8c5dcc7bd3803cf978572d95fffc65cb7dcb6d061001ad8c","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-block-scoping.js",{"sha256":"dff7c4ed0ac3453d109d1131ef34a7626f0e59249b21c500059cccda88f8737d","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-block-scoping.js",{"sha256":"8adba21c8fb40dcae6ab4d56414f336f04e95388a9d9a4a90eda8378744a1663","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-block-scoping.js",{"sha256":"052fd3165592c9e62a40f0ff3f96cb11cfbd7e9bf6e1b227cf409faf7f44e7aa","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-block-scoping.js",{"sha256":"c784d7fdd45efa8a4ff29e8a7d6a9dc2ace7e4a9e656bf583a0db354a9762f3c","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-block-scoping.js",{"sha256":"f03750cb2374f4ccd5627364900b9cd0628e4172a9cba88c8b705f334ae70b9c","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-block-scoping.js",{"sha256":"ed6ba5ca637ae1b182133fb4bbf30057511cf44db1ac13a27e328a9699818268","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-block-scoping.js",{"sha256":"e4fbdfe2d153fb6f4f0bc98590a310556b9331cc12af70aebca1bf0c38f29e6b","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-block-scoping.js",{"sha256":"ea04eec53ddca932af60f2dd079dfd6e1626fddfc9d70df439fb401aa4a0a063","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-block-scoping.js",{"sha256":"a1b90f0c50d3321b7695541705693722f5372c8989dcda0149a2934af62e349e","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-block-scoping.js",{"sha256":"991d5ea5756f57f063197691f7ccfdb2d9963cd6a4f55addb6615117e59937ad","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-block-scoping.js",{"sha256":"3da73903d1288c1b7778889901dce25d2ca93cc4d00a2d5d97c76ad67eb6af68","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-block-scoping.js",{"sha256":"3b27c13c60dadc8e5fa30c2c7df8f58447a39c58e9125254e09e031361c97783","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-block-scoping.js",{"sha256":"fdf70df9f64d368c23e5afb51fdfb5c607aae0fff8e4cd2c829c16fab03cfd5e","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-block-scoping.js",{"sha256":"c3cc535489bc0b12ad48d0b8f6d577bdcd87eb3518d110f30703ae2fabbc0796","caller":false,"alternate":false}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

const sameList = (a,b) => Array.isArray(a) && a.length === b.length &&
  b.every((x,i) => a[i] === x);
const checked = new WeakMap();
const hash = text => createHash("sha256").update(text).digest("hex");

export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  return profile === "annexClosure" && spec !== undefined &&
    row.phase === "positive" && row.type === null && row.sha256 === spec.sha256 &&
    sameList(row.flags,["generated","noStrict"]) && sameList(row.includes,[]) &&
    sameList(row.modes,["sloppy"]) && sameList(row.harness,[...helpers.keys()]);
}

export function verifyEval(row,profile,harness) {
  if (profile !== "annexClosure") return false;
  assert.ok(permitsEval(row,profile),row.path);
  const snapshot = new Map();
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(hash(text),digest,name);
    snapshot.set(name,text);
  }
  checked.set(row,snapshot);
  return true;
}


const fields = ["initialBV","currentBV","varBinding"];
const observations = [
  ["decl","decl","Block-scoped binding value is function object at execution time"],
  [123,123,"Block-scoped binding is mutable"],
  ["decl","decl","Block-scoped binding is independent of outer var-scoped binding"],
];

// Re-run authenticated bytes in an independent realm with only the output
// cells instrumented. The first call stores the function itself. The second
// resolves that old function before overwriting the cell during invocation.
function trace(row,spec,source) {
  const {path} = row;
  const snapshot = checked.get(row);
  assert.ok(snapshot && permitsEval(row,"annexClosure"),path);
  assert.equal(cases.get(path),spec,path);
  assert.equal(hash(source),spec.sha256,path);
  for (const [name,digest] of helpers) assert.equal(hash(snapshot.get(name)),digest,name);
  const other = scriptContext({codeGeneration:{strings:true,wasm:false}});
  for (const [name,text] of snapshot) {
    new Script(text,{filename:"harness/"+name}).runInContext(other,{timeout:1000});
  }
  const evaluator = other.eval;
  const fnProto = other.Function.prototype, objectProto = other.Object.prototype;
  const events = [];
  const values = new Map();
  for (const slot of (spec.caller ? fields : fields.slice(0,2))) {
    assert.equal(slot in other,false,path);
    Object.defineProperty(other,slot,{
      enumerable:true,configurable:true,
      get() {
        const v = values.get(slot);
        events.push(["get",slot,v]);
        return v;
      },
      set(v) {
        events.push(["set",slot,v]);
        values.set(slot,v);
      }
    });
  }
  const out = new Script(source,{filename:path}).runInContext(other,{timeout:1000});
  assert.equal(out,undefined,path);
  assert.equal(other.eval,evaluator,path);
  const f = spec.caller ? values.get("varBinding") : other.f;
  ordinary(path,f,fnProto,objectProto);
  const expected = [
    ...(spec.caller ? [["set","varBinding",f]] : []),
    ["set","initialBV",f],["set","currentBV",123],
    ["get","initialBV",f],
    ["set","initialBV",123],["set","currentBV",123],
    ["get","currentBV",123],
    ...(spec.caller ? [["get","varBinding",f]] : []),
    ["set","initialBV",123],["set","currentBV",123]
  ];
  assert.equal(events.length,expected.length,path);
  for (let i=0;i<events.length;i++) {
    for (let j=0;j<3;j++) assert.equal(events[i][j],expected[i][j],path);
  }
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.ok(checked.has(row) && permitsEval(row,"annexClosure"),path);
  const evaluator = ctx.eval;
  const fnProto = ctx.Function.prototype, objectProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const complete = sameChecks(ctx,path,observations);
  bindings(ctx,path,fields,new Map());
  assert.equal("f" in ctx,false,path);
  assert.equal("_f" in ctx,false,path);
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evaluator,path);
    const projected = new Map([["initialBV",123],["currentBV",123]]);
    const f = spec.caller ? ctx.varBinding : ctx.f;
    ordinary(path,f,fnProto,objectProto);
    if (spec.caller) {
      projected.set("varBinding",f);
      assert.equal("f" in ctx,false,path);
    } else {
      expectData(path,ctx,"f",f,true,true,true);
    }
    bindings(ctx,path,fields,projected);
    alternate(path,ctx,spec.alternate);
    trace(row,spec,source);
  };
});
