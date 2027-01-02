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

test("buffer receivers select just their proposal observer and helper roster",()=>{
  const items = [
    ["immutable","typedImmutableBufferBrand",[],
      "1d1aa788e288630145b756f4a375b309cca9cb2eeabf210fbba877cfe3d3c6e0"],
    ["sliceToImmutable","typedImmutableBufferMethod",["compareArray.js"],
      "34adc5be5f01111289968086847c4f8b364c4adedab64d3a114fffdc9cb3d9a1"],
  ];
  for (const [method,profile,includes,sha256] of items) {
    const path="test/built-ins/ArrayBuffer/prototype/"+method+"/this-is-not-object.js";
    const row={...fixture().row,path,sha256,features:["ArrayBuffer","immutable-arraybuffer"],
      includes,harness:["assert.js","sta.js",...includes]};
    assert.equal(typedImmutableProfile(path),profile);
    assert.equal(ordinaryScript({row,profile}),false);
    route(row,profile);
    for (const other of ["bufferBuild","typedImmutableAtomic","typedImmutableGate",...items.map(x=>x[1])]) {
      if (other!==profile) assert.throws(()=>route(row,other));
    }
    for (const patch of [{sha256:""}, {flags:["onlyStrict"]}, {modes:["sloppy"]}, {features:[]},
        {includes:["testTypedArray.js"]}, {harness:[]}]) assert.throws(()=>route({...row,...patch},profile));
  }
});

test("only the registered immutable cases may opt in to a different factory roster",()=>{
  const item=fixture(), {row,profile}=item;
  assert.equal(typedImmutableProfile(row.path),profile);
  assert.equal(typedImmutableProfile("constructor"),undefined);
  assert.equal(ordinaryScript(item),false);
  route(row,profile);
  const inventory={files:new Map([[row.path,row]]),helpers:4,fixtures:0};
  const base={path:row.path,profile,sha256:row.sha256,modes:row.modes};
  const proof={...base,audit:{"Case1.proved":[],"Case1.composed":["propext"]}};
  assert.throws(()=>coverage(inventory,[{...base,audit:{"Case1.proved":[]}}]));
  const {summary}=coverage(inventory,[proof]);
  assert.deepEqual(summary.composition.profiles.typedImmutableGate,{files:1,variants:2});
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
