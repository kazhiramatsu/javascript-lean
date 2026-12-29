import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { factoryRoster } from "./typed-callback.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";


const cases = new Map([
  ["test/built-ins/Atomics/add/non-shared-int-views-throws.js",{"sha256":"b84dfff5a9733655a2c2330018cbe991300c68c08a1cfe8b569ee7a0bf95b50f","profile":"atomicReject","kind":"add","probes":32}],
  ["test/built-ins/Atomics/and/non-shared-int-views-throws.js",{"sha256":"d045484d4c2af968bca0318072a0e3499e1917b98216a00f672e5815a34daa9b","profile":"atomicReject","kind":"and","probes":32}],
  ["test/built-ins/Atomics/compareExchange/non-shared-int-views-throws.js",{"sha256":"eded25c2289a6605c05f95d37ddeefdfc300c4228ce04c4fe23dddbf48b4017e","profile":"atomicReject","kind":"compareExchange","probes":32}],
  ["test/built-ins/Atomics/exchange/non-shared-int-views-throws.js",{"sha256":"651d176bf0c4a3bd2774bacba0422deca1acf0dc08d431e6c74ae32cd32662f5","profile":"atomicReject","kind":"exchange","probes":32}],
  ["test/built-ins/Atomics/load/non-shared-int-views-throws.js",{"sha256":"c0ac92251e5675123a9a890aba9590842665412aa3231317ec60f0557241d7c9","profile":"atomicReject","kind":"load","probes":32}],
  ["test/built-ins/Atomics/or/non-shared-int-views-throws.js",{"sha256":"dbcec622582ad8602b7c06a73c7566615893d6c12ff2252f002c55122cc59402","profile":"atomicReject","kind":"or","probes":32}],
  ["test/built-ins/Atomics/store/non-shared-int-views-throws.js",{"sha256":"0ebfcec1b57c01074472ccedbd834a5ad5ec39b583621e104272e2b80ccfef85","profile":"atomicReject","kind":"store","probes":32}],
  ["test/built-ins/Atomics/sub/non-shared-int-views-throws.js",{"sha256":"9211c11c4f894ff40197876ac212fe40dd87f176cc0b87702a54030a68d18a2b","profile":"atomicReject","kind":"sub","probes":32}],
  ["test/built-ins/Atomics/xor/non-shared-int-views-throws.js",{"sha256":"7ca3bb8505c858c3b3747bbe40f43943cdcf1421e90f90f09328f83258d2e4cc","profile":"atomicReject","kind":"xor","probes":32}],
]);


const digest = "5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0";
const profiles = new Map([
  ["atomicReject",{flags:[],modes:["sloppy","strict"],includes:["testTypedArray.js"]}]
]);
export const { verifyEval, permitsEval, requireSource, trace } =
  pinned(cases,profiles,new Map([...scripts,["testTypedArray.js",digest]]));

function layout(ctx,path,spec) {
  const ctors = [ctx.Float64Array,ctx.Float32Array,ctx.Float16Array,ctx.Uint8ClampedArray];
  assert.equal(typeof ctx.Float16Array,"function",path);
  assert.equal(typeof ctx.ArrayBuffer.prototype.resize,"function",path);
  assert.equal(typeof ctx.Symbol.iterator,"symbol",path);
  assert.deepEqual(Array.from(ctx.nonAtomicsFriendlyTypedArrayConstructors),ctors,path);
  const roster = factoryRoster(ctx,false).filter(r => ctors.includes(r.ctor));
  assert.equal(roster.length,32,path);
  assert.equal(roster.length,spec.probes,path);
  const op = path.split("/")[3];
  assert.equal(op,spec.kind,path);
  const values = op==="load" ? [0] : op==="compareExchange" ? [0,0,0] : [0,1];
  return {roster,op,values};
}

function extra(ctx,path,spec) {
  const {roster,op,values} = layout(ctx,path,spec);
  const U8 = ctx.Uint8Array, Type = ctx.TypeError;
  const buffers = new Set();
  const clean = noFailure(ctx,path);
  let count = 0;
  function zero(view) {
    for (const byte of new U8(view.buffer)) assert.equal(byte,0,path);
  }
  ctx.Atomics[op] = new Proxy(ctx.Atomics[op],{
    apply(fn,self,args) {
      assert.equal(self,ctx.Atomics,path);
      assert.equal(args.length,values.length+1,path);
      for (let i=0;i<values.length;i++) assert.equal(args[1+i],values[i],path);
      const view = args[0];
      const {ctor,name} = roster[count];
      assert.equal(Object.getPrototypeOf(view),ctor.prototype,path);
      assert.equal(Object.getPrototypeOf(view.buffer),ctx.ArrayBuffer.prototype,path);
      assert.equal(view.length,4,path);
      assert.equal(view.byteOffset,0,path);
      assert.equal(view.buffer.byteLength,4*ctor.BYTES_PER_ELEMENT,path);
      assert.ok(!buffers.has(view.buffer),path);
      buffers.add(view.buffer);
      const rab = ["bound makeResizableArrayBuffer","bound makeGrownArrayBuffer",
        "bound makeShrunkArrayBuffer"].includes(name);
      assert.equal(view.buffer.resizable,rab,path);
      zero(view);
      try { Reflect.apply(fn,self,args); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),Type.prototype,path);
        zero(view);
        count++;
        throw e;
      }
      assert.fail("unexpected successful call in "+path);
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(count,spec.probes,path);
    assert.equal(buffers.size,count,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const {roster,op,values} = layout(ctx,path,spec);
  const Type = ctx.TypeError;
  const checks = literalProbes(ctx,path);
  const clean = noFailure(ctx,path);
  const names = roster.map(({ctor}) => {
    const d = Object.getOwnPropertyDescriptor(ctor,"name");
    assert.deepEqual(d,{value:ctor.name,enumerable:false,configurable:true,writable:false},path);
    return d.value;
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    for (const name of names)
      checks.throws(Type,"Atomics."+op+"(new "+name+"(buffer), "+values.join(", ")+") throws TypeError");
    checks.finish(spec.probes);
    trace(row,mode,spec,source,fresh => extra(fresh,path,spec));
  };
}

export const atomicReject = makeObserver(select(cases,"atomicReject"),monitor);
