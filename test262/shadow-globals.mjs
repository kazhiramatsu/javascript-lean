import assert from "node:assert/strict";
import { Script } from "node:vm";
import { traceHarness } from "./shadow-trace.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/prototype/evaluate/globalthis-available-properties.js",{"sha256":"5cbf45ac3c6243457e83a01b5056b763b689e81f40794193870580b7467e6413","kind":"list","probes":2,"profile":"shadowGlobalsAvailable","features":["ShadowRealm"],"harness":["assert.js","sta.js","compareArray.js"]}],
]);


const catalogue = ["globalThis", "Infinity", "NaN", "undefined", "eval", "isFinite", "isNaN",
  "parseFloat", "parseInt", "decodeURI", "decodeURIComponent", "encodeURI",
  "encodeURIComponent", "AggregateError", "Array", "ArrayBuffer", "BigInt",
  "BigInt64Array", "BigUint64Array", "Boolean", "DataView", "Date", "Error",
  "EvalError", "FinalizationRegistry", "Float16Array", "Float32Array",
  "Float64Array", "Function", "Int8Array", "Int16Array", "Int32Array", "Map",
  "Number", "Object", "Promise", "Proxy", "RangeError", "ReferenceError",
  "RegExp", "Set", "SharedArrayBuffer", "String", "Symbol", "SyntaxError",
  "TypeError", "Uint8Array", "Uint8ClampedArray", "Uint16Array", "Uint32Array",
  "URIError", "WeakMap", "WeakRef", "WeakSet", "Atomics", "JSON", "Math",
  "Reflect"];

function observe(ctx,record,execute,trace) {
  assert.equal(record.kind,"list");
  if (!trace) { assert.equal(execute(ctx),undefined); return; }
  const finish = traceHarness(ctx);
  const proto = ctx.ShadowRealm.prototype;
  const original = proto.evaluate;
  const calls = [];
  let first;
  proto.evaluate = new Proxy(original,{
    apply(target,receiver,args) {
      if (!calls.length) {
        first = receiver;
        assert.equal(Reflect.apply(target,receiver,
          ["this === globalThis && Object.hasOwn(globalThis,'globalThis')"]),true);
      }
      assert.equal(receiver,first);
      assert.equal(args.length,1);
      const value = Reflect.apply(target,receiver,args);
      calls.push([args[0],value]);
      return value;
    },
  });
  assert.equal(execute(ctx),undefined);
  assert.equal(first,new Script("r").runInContext(ctx,{timeout:1000}));
  const events = finish(record,["sameValue","compareArray"]);
  assert.equal(events[0].args[0],"function");
  const names = catalogue.filter(name=>name in ctx);
  assert.ok(names.includes("Object") && names.includes("globalThis"));
  assert.deepEqual([...events[1].args[0]],names);
  assert.deepEqual([...events[1].args[1]],names);
  assert.deepEqual(calls,names.map(n=>["Object.prototype.hasOwnProperty.call(globalThis, '"+n+"')",true]));
}

export const shadowGlobals = {cases,observe};
