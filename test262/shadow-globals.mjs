import assert from "node:assert/strict";
import { Script } from "node:vm";
import { traceHarness } from "./shadow-trace.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/prototype/evaluate/globalthis-available-properties.js",{"sha256":"5cbf45ac3c6243457e83a01b5056b763b689e81f40794193870580b7467e6413","kind":"list","probes":2,"profile":"shadowGlobalsAvailable","features":["ShadowRealm"],"harness":["assert.js","sta.js","compareArray.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/globalthis-config-only-properties.js",{"sha256":"5f4f5c48f98d7d21d33d19de64f450f5eacda6fd43c9b896aa8671c2e0c16051","kind":"config","probes":3,"profile":"shadowGlobalsConfig","features":["ShadowRealm","Array.prototype.includes"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/globalthis-ordinary-object.js",{"sha256":"b13c31d0a5784b1fed20118aef744d26e127582e4b30a882fae69a6e0e9cf9a5","kind":"ordinary","probes":6,"profile":"shadowGlobalsOrdinary","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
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

// These probes are closed Script source. No observer interpolates a value
// computed by the test or a string supplied by its caller.
const before = {
  list: "this === globalThis && Object.hasOwn(globalThis,'globalThis')",
  config: `
    this === globalThis && Object.isExtensible(globalThis) &&
    ['undefined','NaN','Infinity'].every(n => Object.getOwnPropertyDescriptor(globalThis,n).configurable === false) &&
    Reflect.ownKeys(globalThis).every(n => ['undefined','NaN','Infinity'].includes(n) ||
      Object.getOwnPropertyDescriptor(globalThis,n).configurable === true)
  `,
  ordinary: `
    this === globalThis && Object.getPrototypeOf(globalThis) === Object.prototype &&
    !Object.hasOwn(globalThis, "constructor") && !Object.hasOwn(globalThis, "__proto__") &&
    typeof Object.getOwnPropertyDescriptor(Object.prototype,"__proto__").get === "function" &&
    typeof Object.getOwnPropertyDescriptor(Object.prototype,"__proto__").set === "function"
  `,
};
const removed = `
  typeof globalThis === 'undefined' && typeof Object === 'undefined' &&
  typeof Reflect === 'undefined' && typeof Array === 'undefined' &&
  this.undefined === undefined && this.Infinity === 1/0 && this.NaN !== this.NaN
`;

function observe(ctx,record,execute,trace) {
  if (!trace) { assert.equal(execute(ctx),undefined); return; }
  const finish = traceHarness(ctx);
  const proto = ctx.ShadowRealm.prototype;
  const original = proto.evaluate;
  const calls = [];
  let first;
  proto.evaluate = new Proxy(original,{
    apply(target,receiver,args) {
      const read = code => Reflect.apply(target,receiver,[code]);
      if (!calls.length) {
        first = receiver;
        assert.equal(read(before[record.kind]),true,record.kind);
      }
      assert.equal(receiver,first);
      assert.equal(args.length,1);
      const value = Reflect.apply(target,receiver,args);
      calls.push([args[0],value]);
      if (record.kind === "ordinary" && calls.length === 4) {
        assert.equal(read("globalThis.x === 2 && !Object.hasOwn(globalThis,'x')"),true);
      }
      if (record.kind === "ordinary" && calls.length === 5) {
        assert.equal(read(`
          globalThis.x === 1 && !Object.hasOwn(globalThis,'x') &&
          Object.getPrototypeOf(globalThis).x === 1 &&
          Object.getPrototypeOf(Object.getPrototypeOf(globalThis)).x === 2
        `),true);
      }
      if (record.kind === "config" && calls.length === 2) assert.equal(read(removed),true);
      return value;
    },
  });
  assert.equal(execute(ctx),undefined);
  assert.equal(first,new Script("r").runInContext(ctx,{timeout:1000}));
  const events = finish(record,record.kind === "list" ?
    ["sameValue","compareArray"] : Array(record.probes).fill("sameValue"));
  assert.equal(events[0].args[0],"function");
  if (record.kind === "list") {
    const names = catalogue.filter(name=>name in ctx);
    assert.ok(names.includes("Object") && names.includes("globalThis"));
    assert.deepEqual([...events[1].args[0]],names);
    assert.deepEqual([...events[1].args[1]],names);
    assert.deepEqual(calls,names.map(n=>["Object.prototype.hasOwnProperty.call(globalThis, '"+n+"')",true]));
    return;
  }
  const expected = record.kind === "config" ? ["",""] : Array(5).fill(true);
  assert.deepEqual(calls.map(pair=>pair[1]),expected);
  assert.deepEqual(events.slice(1).map(e=>e.args[0]),expected);
}

export const shadowGlobals = {cases,observe};
