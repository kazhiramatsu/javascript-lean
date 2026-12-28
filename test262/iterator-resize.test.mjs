import test from "node:test";
import assert from "node:assert/strict";
import { resizeMetadata, resizePlan, resizeProfile } from "./iterator-resize.mjs";
import { verifyResizeHelpers } from "./for-of-resize.mjs";

const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
const root = "test/built-ins/Array/prototype/";
const scripts = [
  ["every/resizable-buffer-grow-mid-iteration.js","8e8a00007b21cfa2433bb519d3ecf380d4c8f1069e3bbde19e03021fb29a94db","iteratorResizeCallback"],
  ["entries/resizable-buffer-grow-mid-iteration.js",
    "2b1ee89243907f069b62c4d0dac03a6f4cc43ed0044fd4153f9e0fa9bf35b156","iteratorResize"],
  ["keys/resizable-buffer-shrink-mid-iteration.js",
    "a0e9e8d8ce4934394eab5e75f96863e989cd023193c07c0efd38b8452ad26e6c","iteratorResize"],
  ["values/resizable-buffer.js",
    "a0032919c96ad87d6d4a7cb6ae682f06e3f198ca1b08e6999f9675fff5ecb5e1","iteratorRegrow"],
];

test("the resize observers are bound to distinct scripts and both modes", () => {
  for (const [file,sha256,profile] of scripts) {
    const path = root + file;
    const row = {path,sha256,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
      includes,harness:["assert.js","sta.js",...includes]};
    assert.equal(resizeProfile(path),profile);
    resizeMetadata(row,profile);
    for (const edit of [{path:path+".js"},{sha256:""},{phase:"runtime"},{type:"TypeError"},
                         {flags:["onlyStrict"]},{modes:["strict"]},{includes:[]},
                         {harness:row.harness.slice(0,3)}]) {
      assert.throws(() => resizeMetadata({...row,...edit},profile));
    }
    const other = profile === "iteratorResize" ? "iteratorRegrow" : "iteratorResize";
    assert.throws(() => resizeMetadata(row,other));
    assert.throws(() => resizeMetadata({...row,path:root+"x"},undefined));
    const wrong = new Map(row.harness.map(name => [name,""]));
    assert.throws(() => resizePlan(row,"changed source",profile,wrong),
      error => error.message.includes(path));
    assert.throws(() => verifyResizeHelpers(row,wrong),
      error => error.message.includes("assert.js"));
  }
});

test("a similar basename or directory does not enable the resize harness", () => {
  for (const [file] of scripts) {
    assert.equal(resizeProfile(root+"../prototype/"+file),undefined);
    assert.equal(resizeProfile(root.replace("Array","Dummy")+file),undefined);
    assert.equal(resizeProfile(root+file+".js"),undefined);
  }
});
