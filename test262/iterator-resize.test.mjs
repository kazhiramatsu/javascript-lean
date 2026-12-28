import test from "node:test";
import assert from "node:assert/strict";
import { resizeMetadata, resizePlan, resizeProfile } from "./iterator-resize.mjs";
import { searchWindow } from "./resize-search.mjs";
import { verifyResizeHelpers } from "./for-of-resize.mjs";

const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
const root = "test/built-ins/Array/prototype/";
const scripts = [
  ["fill/typed-array-resize.js","f0a4bf72f25ba121d96993706af252b08172440c1e23085e6a7603651390b277","iteratorFillResize"],
  ["copyWithin/resizable-buffer.js","05173b60c29d5b1b202bb5f0731df2cd38ce39f01a53f5be14008b7e6e969a93","iteratorResizeEdit"],
  ["fill/resizable-buffer.js","5e45faa6b8dafe0a7fcea367e83cc56fe590a3cefa593851ef0736c8fe6b8228","iteratorResizeEdit"],
  ["reverse/resizable-buffer.js","4f262b37d6477f62423f3d2a434ab4d0368046c44351ef424ca120d62d9dd732","iteratorResizeEdit"],
  ["slice/resizable-buffer.js","9ffe7856d86850dbcdd7d43955cc16f868c0d0b63946f1ab11fb7a9013c34b18","iteratorSavedSlice"],
  ["slice/coerced-start-end-grow.js","f3bd2154fe4107e12f3f548ef22ffe2dbbad10cfff82fe38a461c813d75fa60d","iteratorResizeSlice"],
  ["slice/coerced-start-end-shrink.js","bdf91a1f0517fa8c92e6de49add9d23392181b188e8209752756b946708f85ac","iteratorResizeSlice"],
  ["at/coerced-index-resize.js","80716d5a07ff0a427b647167fb427456b7f7287e6c4def8530eba9008b1d838e","iteratorAt"],
  ["at/typed-array-resizable-buffer.js","dd5631552811c09019a873d0a0fd3a820f4e31b0d63a0ff681faa76d3fba224a","iteratorAt"],
  ["includes/resizable-buffer-special-float-values.js","afeae949d1a8b5fa8a7e4478fb7681d77e5d4909fa743ea38bac6e9e06154f71","iteratorFloat"],
  ["indexOf/resizable-buffer-special-float-values.js","e837258e42dc8eeb07b71ca567dcbf368123523833e2727acc1dc1fc706f69df","iteratorFloat"],
  ["includes/coerced-searchelement-fromindex-resize.js","e34d8d3aa89a3472516f482f78c9ea4ad58938f89ed4acc3d047435e71eaab2f","iteratorSearch"],
  ["indexOf/coerced-searchelement-fromindex-grow.js","5e7140523ddaf88db160df2ac183e5ea7e32ae35d9c20f44ea4817b99c0e4e45","iteratorSearch"],
  ["indexOf/coerced-searchelement-fromindex-shrink.js","58ead5a6fe099e88235a99e8ea37b5b0b5d0afdcbd5d3e3a0be21ee9a733ad9b","iteratorSearch"],
  ["lastIndexOf/coerced-position-grow.js","61a1c980b541d6b7e8beb726782375106997bc688ece9191fd613011cc5298c9","iteratorSearch"],
  ["lastIndexOf/coerced-position-shrink.js","60ca8758bc0fdaca91057adfe2ba6851d13f2f1ff84d929774ac5427a616d2b3","iteratorSearch"],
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
    const required = ["iteratorStable","iteratorLocate","iteratorSearch","iteratorFloat","iteratorAt"].includes(profile) ? includes.slice(1) : includes;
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

test("four-element searches keep the original limit while reading the resized view", () => {
  for (const [zero,one] of [[0,1],[0n,1n]]) {
    const short = [zero,one], grown = [one,one,one,one,zero,zero];
    assert.equal(searchWindow("includes",short,undefined,0),true);
    assert.equal(searchWindow("indexOf",short,undefined,0),-1);
    assert.equal(searchWindow("lastIndexOf",short,undefined,2),-1);
    assert.equal(searchWindow("lastIndexOf",short,one,2),1);
    assert.equal(searchWindow("includes",grown,zero,0),false);
    assert.equal(searchWindow("indexOf",grown,zero,0),-1);
    assert.equal(searchWindow("lastIndexOf",grown,zero,-1),-1);
    assert.equal(searchWindow("lastIndexOf",grown,one,-4),0);
    assert.equal(searchWindow("indexOf",grown,one,-4),0);
    assert.equal(searchWindow("indexOf",[],zero,0),-1);
    assert.equal(searchWindow("includes",[],undefined,0),true);
  }
});

test("a stored NaN differs from a write past the end of a float view", () => {
  for (const C of [Float32Array,Float64Array,globalThis.Float16Array].filter(Boolean)) {
    const data = new C(new ArrayBuffer(2*C.BYTES_PER_ELEMENT,{maxByteLength:4*C.BYTES_PER_ELEMENT}));
    data[2] = NaN;
    assert.equal(Array.prototype.includes.call(data,NaN),false);
    data[1] = NaN;
    assert.equal(Array.prototype.includes.call(data,NaN),true);
    assert.equal(Array.prototype.indexOf.call(data,NaN),-1);
    assert.equal(Array.prototype.lastIndexOf.call(data,NaN),-1);
  }
});
