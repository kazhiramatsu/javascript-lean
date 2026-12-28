import assert from "node:assert/strict";
import test from "node:test";
import { publicationCases } from "./eval-preflight.mjs";
import {
  checkPublication, publicationPath, publicationPaths, publishedKey, validatePublication,
} from "./eval-publication.mjs";

test("eval publication discrepancies have fixed source, mode and profile boundaries", () => {
  const direct = publicationPaths("evalPreflightSloppy");
  const indirect = publicationPaths("evalPreflight");
  assert.equal(direct.length,2);
  assert.equal(indirect.length,2);
  assert.equal(new Set([...direct,...indirect]).size,4);
  assert.deepEqual(publicationPaths("other"),[]);
  assert.equal(publicationPath(""),false);
  for (const spec of publicationCases) {
    const { path, sha256, profile } = spec;
    assert.equal(publicationPath(path),true);
    assert.ok((spec.direct ? direct : indirect).includes(path));
    const row = {path,sha256,phase:"positive",type:null,harness:["assert.js","sta.js"],
      includes:[],features:[],flags:spec.direct ? ["noStrict"] : [],
      modes:spec.direct ? ["sloppy"] : ["sloppy","strict"]};
    validatePublication(row,profile);
    assert.throws(() => validatePublication(row,spec.direct ? "evalPreflight" : "evalPreflightSloppy"));
    for (const change of [{path:path+"x"},{sha256:""},{phase:"runtime"},{flags:["onlyStrict"]},
      {includes:["propertyHelper.js"]},{modes:["strict"]},{harness:["assert.js"]}]) {
      assert.throws(() => validatePublication({...row,...change},profile));
    }
  }
});

test("only the exact preceding function or variable may leak into the global object", () => {
  for (const spec of publicationCases) {
    const { path } = spec;
    const key = spec.direct ? "shouldNotBeDefined" : "shouldNotBeDefined1";
    assert.equal(publishedKey(path),key);
    const value = spec.kind.endsWith("Fn") ? { [key]() {} }[key] : undefined;
    const make = () => Object.defineProperty({Function,[key]:value},"NaN",{value:NaN});
    assert.equal(checkPublication(make(),path).value,value);
    for (const attr of ["writable","enumerable","configurable"])
      assert.throws(() => checkPublication(Object.defineProperty(make(),key,{[attr]:false}),path));
    for (const replacement of [0, null, function wrong() {}, { [key](v) { return v; } }[key]])
      assert.throws(() => checkPublication(Object.assign(make(),{[key]:replacement}),path));
    if (value !== undefined)
      assert.throws(() => checkPublication(Object.assign(make(),{[key]:undefined}),path));
    const missing = make();
    delete missing[key];
    assert.throws(() => checkPublication(missing,path));
    assert.throws(() => checkPublication({Function,[key]:value,NaN},path));
    assert.throws(() => checkPublication(Object.assign(make(),{shouldNotBeDefined2:undefined}),path));
    assert.throws(() => checkPublication(
      Object.defineProperty(make(),key,{get() { return value; }}),path));
  }
});
