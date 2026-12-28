import assert from "node:assert/strict";
import test from "node:test";
import { bindingPath, typedPath, bindingMessage, typedMessage, validateBindings } from "./binding-resolution.mjs";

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
