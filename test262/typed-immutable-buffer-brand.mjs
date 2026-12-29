import assert from "node:assert/strict";
import { immutableBufferVM } from "./immutable-buffer-vm.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/immutable/this-has-no-arraybufferdata-internal.js",{"sha256":"6e9aea93a82536e3e5ddbd739f88274fba5333fa75960e8c5a71fe6365906882","kind":"objects","profile":"typedImmutableBufferBrand","shared":false,"probes":9,"key":"immutable","features":["DataView","Int8Array","ArrayBuffer","immutable-arraybuffer"],"includes":[]}],
  ["test/built-ins/ArrayBuffer/prototype/immutable/this-is-not-object.js",{"sha256":"1d1aa788e288630145b756f4a375b309cca9cb2eeabf210fbba877cfe3d3c6e0","kind":"primitives","profile":"typedImmutableBufferBrand","shared":false,"probes":10,"key":"immutable","features":["ArrayBuffer","immutable-arraybuffer"],"includes":[]}],
  ["test/built-ins/ArrayBuffer/prototype/immutable/this-is-sharedarraybuffer.js",{"sha256":"a71a946ea25a999903f9ba8ed20f73e11e47e4fd8b753a94870e79cb25f62593","kind":"shared","profile":"typedImmutableBufferBrand","shared":false,"probes":2,"key":"immutable","features":["SharedArrayBuffer","ArrayBuffer","immutable-arraybuffer"],"includes":[]}],
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/this-has-no-arraybufferdata-internal.js",{"sha256":"9d8b32a99912636f5f09691f06e0c89e0f2d7fe8919886900f41a1916c50bb1b","kind":"objects","profile":"typedImmutableBufferMethod","shared":false,"probes":17,"key":"sliceToImmutable","features":["DataView","Int8Array","ArrayBuffer","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/this-is-not-object.js",{"sha256":"34adc5be5f01111289968086847c4f8b364c4adedab64d3a114fffdc9cb3d9a1","kind":"primitives","profile":"typedImmutableBufferMethod","shared":false,"probes":19,"key":"sliceToImmutable","features":["ArrayBuffer","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/this-is-sharedarraybuffer.js",{"sha256":"7ffb44132f460d693fedc41684deed0d644f866c0b71a7d36757c5216cb2448d","kind":"shared","profile":"typedImmutableBufferMethod","shared":false,"probes":3,"key":"sliceToImmutable","features":["SharedArrayBuffer","ArrayBuffer","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/transferToImmutable/this-has-no-arraybufferdata-internal.js",{"sha256":"b5208f104246a9873da1509e2575fe58c5a4bb1a7d7ca69f51ad7d04792524e9","kind":"objects","profile":"typedImmutableBufferMethod","shared":false,"probes":17,"key":"transferToImmutable","features":["DataView","Int8Array","ArrayBuffer","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/transferToImmutable/this-is-not-object.js",{"sha256":"9da0177a0ced06045848478eec35fff80ad6635177eeec405d53683e9f0edcf1","kind":"primitives","profile":"typedImmutableBufferMethod","shared":false,"probes":19,"key":"transferToImmutable","features":["ArrayBuffer","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/transferToImmutable/this-is-sharedarraybuffer.js",{"sha256":"86cd5f946ff65f031435e4dd24bed53983f81e7e9788e35954b1ff049d3e1ff0","kind":"shared","profile":"typedImmutableBufferMethod","shared":false,"probes":3,"key":"transferToImmutable","features":["SharedArrayBuffer","ArrayBuffer","immutable-arraybuffer"],"includes":["compareArray.js"]}],
]);

const objectLabels = ["plain object","array","function","ArrayBuffer.prototype","TypedArray","DataView"];
const primitiveLabels = ["undefined","null","number","string","true","false",
  "unique symbol","registered symbol","bigint"];

function rows(ctx,spec,path) {
  if (spec.kind === "shared") {
    assert.equal(Object.getPrototypeOf(ctx.sab),ctx.SharedArrayBuffer.prototype,path);
    assert.equal(ctx.sab.byteLength,4,path);
    return [[undefined,ctx.sab]];
  }
  const labels = spec.kind === "objects" ? objectLabels : primitiveLabels;
  const values = ctx.badReceivers;
  assert.equal(values.length,labels.length,path);
  assert.equal(ctx.i,labels.length,path);
  for (const [i,name] of labels.entries()) {
    assert.equal(values[i].length,2,path);
    assert.equal(values[i][0],name,path);
  }
  if (spec.kind === "objects") {
    assert.equal(Object.getPrototypeOf(values[0][1]),ctx.Object.prototype,path);
    assert.equal(Object.getPrototypeOf(values[1][1]),ctx.Array.prototype,path);
    assert.equal(typeof values[2][1],"function",path);
    assert.equal(values[3][1],ctx.ArrayBuffer.prototype,path);
    assert.equal(Object.getPrototypeOf(values[4][1]),ctx.Int8Array.prototype,path);
    assert.equal(Object.getPrototypeOf(values[5][1]),ctx.DataView.prototype,path);
    for (const i of [4,5]) {
      const view = values[i][1];
      assert.equal(view.byteLength,8,path);
      assert.equal(Object.getPrototypeOf(view.buffer),ctx.ArrayBuffer.prototype,path);
      assert.notEqual(view,view.buffer,path);
    }
    const prototype = spec.key === "immutable" ?
      "invoked as prototype property access" : "invoked as prototype method";
    return [...values,[prototype,ctx.ArrayBuffer.prototype],["invoked as function",undefined]];
  }
  const tag = spec.key === "immutable" ? "s" : "1";
  for (const [i,v] of [undefined,null,42,"1",true,false].entries()) assert.equal(values[i][1],v,path);
  assert.equal(typeof values[6][1],"symbol",path);
  assert.equal(values[6][1].description,tag,path);
  assert.equal(Symbol.keyFor(values[6][1]),undefined,path);
  assert.equal(Symbol.keyFor(values[7][1]),tag,path);
  assert.equal(values[8][1],1n,path);
  return [...values];
}

function instrument(ctx,spec,path) {
  const log = [];
  const current = new Set();
  const getter = spec.key === "immutable";
  const proto = ctx.ArrayBuffer.prototype;
  const d = Object.getOwnPropertyDescriptor(proto,spec.key);
  const attr = getter ? "get" : "value";
  let active;
  const wrapped = new Proxy(d[attr],{apply(fn,self,args) {
    assert.ok(active && !active.call,path);
    active.call = {self,args:[...args]};
    try {
      return Reflect.apply(fn,self,args);
    } catch (error) {
      assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
      active.error = error;
      throw error;
    }
  }});
  Object.defineProperty(proto,spec.key,{...d,[attr]:wrapped});
  for (const key of ["sameValue","throws","compareArray"]) {
    ctx.assert[key] = new Proxy(ctx.assert[key],{apply(fn,self,args) {
      const e = {key,args:[...args]};
      log.push(e);
      if (key === "throws") active = e;
      if (key === "compareArray") {
        assert.equal(args[0],ctx.calls,path);
        assert.ok(!current.has(args[0]),path);
        current.add(args[0]);
        for (const a of [args[0],args[1]]) {
          assert.equal(Object.getPrototypeOf(a),ctx.Array.prototype,path);
          assert.equal(a.length,0,path);
        }
      }
      try {
        const ret = Reflect.apply(fn,self,args);
        assert.equal(ret,undefined,path);
        return ret;
      } finally {
        if (key === "throws") active = undefined;
      }
    }});
  }
  return () => {
    const expected = rows(ctx,spec,path);
    assert.equal(getter ? ctx.getter : ctx.fn,wrapped,path);
    let i=0;
    const kind = log[i++];
    assert.equal(kind.key,"sameValue",path);
    assert.deepEqual(kind.args,["function","function",
      getter ? "Getter must exist." : "Method must exist."],path);
    for (const [j,[label,receiver]] of expected.entries()) {
      const event = log[i++];
      assert.equal(event.key,"throws",path);
      assert.equal(event.args.length,label === undefined ? 2 : 3,path);
      assert.equal(event.args[0],ctx.TypeError,path);
      assert.equal(event.args[2],label,path);
      assert.ok(event.error,path);
      assert.equal(event.call.self,receiver,path);
      const args = event.call.args;
      if (getter) {
        assert.equal(args.length,0,path);
        continue;
      }
      if (spec.key === "sliceToImmutable") {
        assert.equal(args.length,2,path);
        assert.equal(args[0],ctx.start,path);
        assert.equal(args[1],ctx.end,path);
      } else {
        assert.equal(args.length,1,path);
        if (spec.kind !== "shared") assert.equal(args[0],ctx.newLength,path);
      }
      for (const arg of args) assert.equal(typeof Object.getOwnPropertyDescriptor(arg,"valueOf").value,"function",path);
      const empty = log[i++];
      assert.equal(empty.key,"compareArray",path);
      assert.equal(empty.args.length,3,path);
      const prefix = label === undefined ? "" : "["+label+
        (spec.kind === "objects" && j >= objectLabels.length ? "] " : " receiver] ");
      assert.equal(empty.args[2],prefix+(label === undefined ?
        "Must verify non-SharedArrayBuffer receiver before reading arguments." :
        "Must verify internal slots before reading arguments."),path);
    }
    assert.equal(i,log.length,path);
    return log.length;
  };
}

export const { identify:typedImmutableBufferBrandProfile, metadata:typedImmutableBufferBrandMetadata,
  observe:observeTypedImmutableBufferBrand } = immutableBufferVM(import.meta.url,cases,instrument);
