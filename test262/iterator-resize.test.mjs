import test from "node:test";
import assert from "node:assert/strict";
import { resizeMetadata, resizePlan, resizeProfile } from "./iterator-resize.mjs";
import { verifyResizeHelpers } from "./for-of-resize.mjs";

const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
const root = "test/built-ins/Array/prototype/";
const scripts = [
  ["lastIndexOf/resizable-buffer.js","09b749af1b71c21d79348aaa1ee74faf47bff807c66a125633f17add16f20501","iteratorLocate"],
  ["every/resizable-buffer.js","82c3edb5ea53af2d4c7e21e4e1548bb526d74c389ba7e6b9c64961babd1ef73b","iteratorStable"],
  ["reduceRight/resizable-buffer.js","5afc6c6b72012d297fd37a9e50c61821bf343d8eed27576d8df0b25c5e21fe19","iteratorStableArray"],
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
    const required = (profile === "iteratorStable" || profile === "iteratorLocate") ? includes.slice(1) : includes;
    const row = {path,sha256,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
      includes:required,harness:["assert.js","sta.js",...required]};
    assert.equal(resizeProfile(path),profile);
    resizeMetadata(row,profile);
    for (const edit of [{path:path+".js"},{sha256:""},{phase:"runtime"},{type:"TypeError"},
                         {flags:["onlyStrict"]},{modes:["strict"]},{includes:[]},
                         {harness:row.harness.slice(0,-1)}]) {
      assert.throws(() => resizeMetadata({...row,...edit},profile));
    }
    const other = profile === "iteratorResize" ? "iteratorRegrow" : "iteratorResize";
    assert.throws(() => resizeMetadata(row,other));
    assert.throws(() => resizeMetadata({...row,path:root+"x"},undefined));
    const wrong = new Map(row.harness.map(name => [name,""]));
    assert.throws(() => resizePlan(row,"changed source",profile,wrong),
      error => error.message.includes(path));
    assert.throws(() => verifyResizeHelpers(row,wrong,required === includes),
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
