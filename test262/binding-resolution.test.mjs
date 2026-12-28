import assert from "node:assert/strict";
import test from "node:test";
import { coverage } from "./coverage.mjs";
import { bindingPath, typedPath, bindingMessage, typedMessage, validateBindings } from "./binding-resolution.mjs";

test("deleted binding witnesses occupy only the disagreement lane", () => {
  for (const [path,profile,features,sha256] of [
    [bindingPath,"withCapture",[],"9afe8b6819631896698a0552df50d750ddfa6803429ed99c6d8b13b8680cee79"],
    [typedPath,"withTyped",["TypedArray"],"9d130255780c1b557606655d834e33acd1e8b39f2a67f27665f172f6ba75dd4d"],
  ]) {
    const modes = ["sloppy"], proof = {path,profile,modes,sha256};
    const row = {path,phase:"positive",flags:["noStrict"],features,sha256,type:null,modes,
      includes:[],harness:["assert.js","sta.js"],section:"language"};
    const inventory = {files:new Map([[path,row]])};
    const {summary} = coverage(inventory,[],[proof]);
    assert.deepEqual(summary.divergences,{files:1,variants:1});
    assert.equal(summary.totals.proved,0);
    assert.throws(() => coverage(inventory,[proof]));
    const wrong = profile === "withCapture" ? "withTyped" : "withCapture";
    assert.throws(() => coverage(inventory,[],[{...proof,profile:wrong}]));
    row.features = ["other"];
    assert.throws(() => coverage(inventory,[],[proof]));
  }
});

const versions = ["v25.2.1","v26.15.1"];
const data = (value,configurable) => ({value,writable:true,enumerable:true,configurable});

test("binding disagreements require the original failure, target descriptors and all controls in both runtimes", () => {
  const redirected = () => ({local:null,global:data(true,false)});
  const results = versions.map(node => ({
    node,raw:{message:bindingMessage,events:[],...redirected()},
    controls:[{local:data(false,true),global:data("undefined",false)},redirected(),redirected()]
  }));
  assert.equal(validateBindings(bindingPath,results),1);
  for (const change of [
    r => { r.raw.message = null; },
    r => { r.raw.local = data(true,true); },
    r => { r.raw.global.configurable = true; },
    r => { r.controls[0].global.value = true; },
    r => { r.controls.pop(); },
  ]) {
    const altered = structuredClone(results);
    change(altered[1]);
    assert.throws(() => validateBindings(bindingPath,altered));
  }
});

test("the typed prototype case distinguishes the callback error from the harness error", () => {
  const raw = {message:typedMessage,events:[],keys:[],inherited:false};
  const results = versions.map(node => ({node,raw,inspection:{...raw,events:["TypeError"]}}));
  assert.equal(validateBindings(typedPath,results),1);
  assert.throws(() => validateBindings(typedPath,results.slice(1)));
  for (const patch of [{keys:["NaN"]},{inherited:true},{message:null},{events:[]},
      {events:["ReferenceError"]},{events:["TypeError","TypeError"]}]) {
    const altered = structuredClone(results);
    Object.assign(altered[0].inspection,patch);
    assert.throws(() => validateBindings(typedPath,altered));
  }
});
