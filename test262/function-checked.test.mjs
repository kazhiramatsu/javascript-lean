import test from "node:test";
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { argumentRealm, pinned } from "./function-checked.mjs";
import { scriptContext } from "./realm.mjs";

test("both arguments iterator checks retain intrinsic identity and reject altered attributes", () => {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const realm = argumentRealm(ctx,"fresh arguments");
  const run = source => new Script(source).runInContext(ctx,{timeout:1000});
  run("var result = (function(x){ return arguments; })(42), args = (function(x = 0){ return arguments; })();");
  const mapped = realm.read("result"), unmapped = realm.read("args");
  assert.equal(mapped.a[0],42);
  assert.equal(typeof mapped.d.value,"function");
  assert.equal(unmapped.d.get,unmapped.d.set);
  assert.equal(typeof unmapped.d.get,"function");
  assert.notEqual(mapped.a,unmapped.a);
  assert.throws(() => realm.read("x"));
  run("Object.defineProperty(result, Symbol.iterator, { writable: false }); args[Symbol.iterator] = function values(){};");
  for (const name of ["args","result"]) assert.throws(() => realm.read(name));
});

test("trace time limits come from the registered profile and remain bounded", () => {
  const source = "6*7";
  const spec = {profile:"local",sha256:sha256(source)};
  const cases = new Map([["sample.js",spec]]);
  const row = {path:"sample.js",sha256:spec.sha256,phase:"positive",type:null,flags:[],
    includes:[],modes:["sloppy"],harness:[],scriptTimeoutMs:0};
  function run(scriptTimeoutMs) {
    const profiles = new Map([["local",{modes:["sloppy"],flags:[],scriptTimeoutMs}]]);
    const {verifyEval,trace} = pinned(cases,profiles,new Map());
    assert.equal(verifyEval(row,"local",new Map()),false);
    let seen;
    trace(row,"sloppy",spec,source,()=>value=>{seen=value;});
    assert.equal(seen,42);
  }
  run();
  run(5000);
  for (const timeout of [0,-1,5001,1.5,"5000",Infinity])
    assert.throws(()=>run(timeout),e=>e.code==="ERR_ASSERTION" && e.message==="sample.js");
});
