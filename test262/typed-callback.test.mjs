import test from "node:test";
import assert from "node:assert/strict";
import { callbackMetadata, callbackProfile, factoryRoster } from "./typed-callback.mjs";

test("typed callback profiles bind the content kind, methods and helper list", () => {
  const root = "test/built-ins/TypedArray/prototype/";
  const row = {path:root+"every/BigInt/callbackfn-not-callable-throws.js",
    phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
    features:["BigInt","Symbol","TypedArray"],includes:["testTypedArray.js"],
    harness:["assert.js","sta.js","testTypedArray.js"]};
  const name = "typedCallbackGate";
  callbackMetadata(row,name);
  assert.equal(callbackProfile(row.path),name);
  assert.equal(callbackProfile(root+"map/callbackfn-this.js"),"typedCallback");
  assert.equal(callbackProfile(root+"find/predicate-is-not-callable-throws.js"),name);
  assert.equal(callbackProfile(root+"reduce/callbackfn-is-not-callable-throws.js"),name);
  assert.equal(callbackProfile(root+"forEach/callbackfn-is-not-callable.js"),name);
  const strict = {...row,path:root+"find/predicate-call-this-strict.js",flags:["onlyStrict"],modes:["strict"],features:["TypedArray"]};
  callbackMetadata(strict,"typedCallbackThisStrict");
  assert.throws(() => callbackMetadata({...strict,flags:[]},"typedCallbackThisStrict"));
  for (const file of ["map/callbackfn-thisx.js","reduce/Other/callbackfn-this.js","join/callbackfn-this.js"])
    assert.equal(callbackProfile(root+file),undefined);
  for (const patch of [{flags:["generated"]},{features:["Symbol","TypedArray"]},{includes:[]},
    {type:"TypeError"},{modes:["strict"]},{harness:[]},{path:root+"every/callbackfn-not-callable-throws.js"}])
    assert.throws(() => callbackMetadata({...row,...patch},name));
  assert.throws(() => callbackMetadata(row,"typedCallback"));
});

test("typed callback checks reject changes to the factory traversal", () => {
  function makePassthrough() {}
  function makeArray() {}
  function makeArrayLike() {}
  function makeIterable() {}
  function makeArrayBuffer() {}
  const factories = [makePassthrough,makeArray,makeArrayLike,makeIterable,makeArrayBuffer];
  const ctx = {ArrayBuffer:{prototype:{}},Symbol,BigInt64Array,BigUint64Array,
    bigIntArrayConstructors:[BigInt64Array,BigUint64Array],typedArrayCtorArgFactories:factories,
    makePassthrough,makeArray,makeArrayLike,makeIterable,makeArrayBuffer};
  const plan = factoryRoster(ctx,true);
  assert.equal(plan.length,10);
  assert.equal(plan[1].ctor,BigUint64Array);
  assert.equal(plan[2].name,"bound makeArray");
  assert.throws(() => factoryRoster({...ctx,typedArrayCtorArgFactories:factories.toReversed()},true));
  assert.throws(() => factoryRoster({...ctx,bigIntArrayConstructors:[BigUint64Array,BigInt64Array]},true));
  ctx.ArrayBuffer.prototype.transferToImmutable = function() {};
  assert.throws(() => factoryRoster(ctx,true),/immutable/);
  assert.deepEqual(factoryRoster(ctx,true,true),plan.slice(0,2));
});
