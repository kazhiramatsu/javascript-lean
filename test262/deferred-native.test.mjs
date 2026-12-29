import assert from "node:assert/strict";
import test from "node:test";
import manifest from "./deferred-graphs.json" with {type:"json"};
import { deferred, deferredProfile, measureDeferred, validateDeferred } from "./deferred-native.mjs";

test("deferred evaluation uses only authenticated, static, closed graphs", () => {
  assert.equal(Object.keys(manifest.roots).length,70);
  assert.equal(deferredProfile("toString"),undefined);
  assert.equal(deferred("dynamicDormant"),false);
  for (const [path,entry] of Object.entries(manifest.roots)) {
    const feature = path.endsWith("/ignore-private-name-access.js");
    const profile = deferredProfile(path);
    assert.equal(profile,feature ? "moduleDeferredPrivate" : "moduleDeferred");
    const names = [entry.dependency,"./setup_FIXTURE.js"];
    assert.equal(new Set(names).size,2);
    for (const n of names) assert.match(manifest.inputs[n],/^[0-9a-f]{64}$/);
    const row = {path,sha256:entry.sha256,phase:"positive",type:null,modes:["module"],
      flags:["generated","module"],harness:["assert.js","sta.js"],includes:[],
      features:feature ? ["import-defer","nonextensible-applies-to-private"] : ["import-defer"]};
    validateDeferred(row,profile,names);
    for (const changes of [{features:[]},{modes:["strict"]},{harness:row.harness.toReversed()},
      {features:feature ? ["import-defer"] : ["import-defer","dynamic-import"]},
      {flags:["module"]},{includes:["asyncHelpers.js"]},{path:path+".js"},{sha256:"f".repeat(64)}]) {
      assert.throws(() => validateDeferred({...row,...changes},profile,names));
    }
    for (const ns of [[],names.toReversed(),names.slice(0,1),[...names,"./unknown.js"]]) {
      assert.throws(() => validateDeferred(row,profile,ns));
    }
    assert.throws(() => measureDeferred({row,profile,source:"import.defer('x');",
      dependencies:names.map(specifier => ({specifier}))},new Map()),
      err => err.code === "ERR_ASSERTION" && err.expected === row.sha256);
  }
});
