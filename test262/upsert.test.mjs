import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { observeUpsert, temporalNode, observeTemporal } from "./temporal.mjs";
import { upsertMetadata, upsertProfile } from "./upsert.mjs";

function example() {
  const source = `const store = new Map();
    if (store.getOrInsert("x", 7) !== 7) throw new Error("unexpected result");
    if (!delete WeakMap.prototype.getOrInsertComputed) throw new Error("cannot delete");`;
  const row = { path:"test/built-ins/Map/prototype/getOrInsert/isolation.js",
    phase:"positive",type:null,flags:[],modes:["sloppy","strict"],features:["upsert"],
    includes:[],harness:["assert.js","sta.js"],
    sha256:createHash("sha256").update(source).digest("hex") };
  return { row,source,profile:"keyedRequest" };
}

test("upsert requires the expected features, helpers, goal and modes", () => {
  const {row,profile} = example();
  upsertMetadata(row,profile);
  assert.equal(upsertProfile("__proto__"),false);
  for (const wrong of ["keyedExtrasDynamic","keyedRequestStrict","keyedExtrasArray",
    "keyedInsertConstructors","keyedTable","temporalGetter","constructor"])
    assert.throws(() => upsertMetadata(row,wrong));
  for (const edit of [{features:[]},{features:["upsert","cross-realm"]},{flags:["onlyStrict"]},
      {modes:["strict"]},{phase:"runtime"},{harness:[]},{path:row.path.replace("/getOrInsert/","/set/")}])
    assert.throws(() => upsertMetadata({ ...row,...edit },profile));
  const special = "test/built-ins/WeakMap/prototype/getOrInsertComputed/adds-value-different-callbackfn.js";
  for (const p of [profile,"keyedExtrasDynamic"])
    assert.throws(() => upsertMetadata({ ...row,path:special },p));
});

test("the second native runtime executes upsert in an independent realm for each mode",
    { skip: !process.env.TEST262_TEMPORAL_NODE }, () => {
  const item = example(), helpers = new Map(item.row.harness.map(name => [name,""]));
  assert.deepEqual(observeUpsert([item],helpers),{ node:temporalNode,files:1,observations:2 });
  assert.throws(() => observeTemporal([item],helpers));
  assert.throws(() => observeUpsert([item,item],helpers));
  assert.throws(() => observeUpsert([{ ...item, source:item.source+" " }],helpers));
  assert.throws(() => observeUpsert([item],new Map()));
});
