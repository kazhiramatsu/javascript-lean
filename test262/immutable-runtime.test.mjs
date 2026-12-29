import assert from "node:assert/strict";
import test from "node:test";
import { coverage } from "./coverage.mjs";
import { route, ordinaryScript } from "./check.mjs";
import { sha256 } from "./inventory.mjs";
import { observeImmutable, typedImmutableProfile } from "./immutable-runtime.mjs";

function fixture() {
  const path="test/built-ins/TypedArray/prototype/fill/immutable-buffer.js";
  const includes=["testTypedArray.js","compareArray.js"];
  const row={path,section:"built-ins",phase:"positive",type:null,flags:[],
    modes:["sloppy","strict"],features:["TypedArray","immutable-arraybuffer"],
    includes,harness:["assert.js","sta.js",...includes],sha256:sha256("fixture")};
  return {row,source:"fixture",profile:"typedImmutableGate"};
}

test("only the registered immutable cases may opt in to a different factory roster",()=>{
  const item=fixture(), {row,profile}=item;
  assert.equal(typedImmutableProfile(row.path),profile);
  assert.equal(typedImmutableProfile("constructor"),undefined);
  assert.equal(ordinaryScript(item),false);
  route(row,profile);
  const inventory={files:new Map([[row.path,row]]),helpers:4,fixtures:0};
  const proof={path:row.path,profile,sha256:row.sha256,modes:row.modes};
  const {summary}=coverage(inventory,[proof]);
  assert.deepEqual(summary.immutable,
    {node:"v26.15.1",flag:"--js-immutable-arraybuffer",files:1,observations:2});
  assert.equal(summary.temporal.files+summary.upsert.files+summary.iteratorConcat.files,0);
  assert.equal(coverage(inventory,[]).summary.immutable.files,0);
  assert.equal(observeImmutable([],new Map()),undefined);
  for (const other of ["typedSetGate","typedImmutableUnknown","__proto__"]) {
    assert.equal(ordinaryScript({...item,profile:other}),false);
    assert.throws(()=>route(row,other));
    assert.throws(()=>coverage(inventory,[{...proof,profile:other}]));
    assert.throws(()=>observeImmutable([{...item,profile:other}],new Map()));
  }
  for (const patch of [{path:row.path.replace("immutable-buffer","mutable")},{flags:["noStrict"]},
    {modes:["strict"]},{features:["TypedArray"]},{harness:[]},{includes:row.includes.toReversed()}])
    assert.throws(()=>route({...row,...patch},profile));
  assert.throws(()=>observeImmutable([{...item,source:"replacement"}],new Map()));
});
