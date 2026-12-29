import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";


const cases = new Map([
  ["test/built-ins/Atomics/add/revalidate-range.js",{"sha256":"6fa23ddabea1ee792ae239eb18f96c27a2782d947eb463287bf79bda3ff31b93","profile":"atomicRevalidate","kind":"add","probes":56}],
  ["test/built-ins/Atomics/and/revalidate-range.js",{"sha256":"e736b018476d7c0ee318f1b613af906dba40bb53e94c09c158aae6abd152c6fc","profile":"atomicRevalidate","kind":"and","probes":56}],
  ["test/built-ins/Atomics/compareExchange/revalidate-range.js",{"sha256":"438166ddef55941f00cf85c960ced44e849312dcabb41494b41006798f549150","profile":"atomicRevalidate","kind":"compareExchange","probes":56}],
  ["test/built-ins/Atomics/exchange/revalidate-range.js",{"sha256":"0c066f71bccbf3f21c389976d1fef7d4f3da3fd21cf680c5572a0046f6a794fd","profile":"atomicRevalidate","kind":"exchange","probes":56}],
  ["test/built-ins/Atomics/load/revalidate-range.js",{"sha256":"9cddd133152d73daea64dd286c3be4df5414f1e02fceb04cfa5bc08d6fc17c2d","profile":"atomicRevalidate","kind":"load","probes":56}],
  ["test/built-ins/Atomics/or/revalidate-range.js",{"sha256":"b0f3a9b3dc379eb99442b512a2bc426cb13fa46350be9b0b14930c80a4c77140","profile":"atomicRevalidate","kind":"or","probes":56}],
  ["test/built-ins/Atomics/store/revalidate-range.js",{"sha256":"27d2ee353e1fb01543ce310c55295be05960f175bbdeff94bc2b1e7708f5243a","profile":"atomicRevalidate","kind":"store","probes":56}],
  ["test/built-ins/Atomics/sub/revalidate-range.js",{"sha256":"e44ac5cfa3ebf635b39f502f062e4644b0be12fa76ed075961dcf9c4e4e459c2","profile":"atomicRevalidate","kind":"sub","probes":56}],
  ["test/built-ins/Atomics/xor/revalidate-range.js",{"sha256":"62bafafdd429e04d50e230f5b552791d16af686d0b6cde3266c7bffed8c821ba","profile":"atomicRevalidate","kind":"xor","probes":56}],
]);

const helpers = new Map([
  ["testAtomics.js","b8a4586e68cd3af01d1297c1ed19f82c59438c731bf847b3325f81ca4b801f33"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);
const profiles = new Map([
  ["atomicRevalidate",{flags:[],modes:["sloppy","strict"],includes:[...helpers.keys()]}]
]);
export const { verifyEval, permitsEval, requireSource, trace } =
  pinned(cases,profiles,new Map([...scripts,...helpers]));

function layout(ctx,path) {
  const numeric = [ctx.Int32Array,ctx.Int16Array,ctx.Int8Array,
    ctx.Uint32Array,ctx.Uint16Array,ctx.Uint8Array];
  const bigint = [ctx.BigInt64Array,ctx.BigUint64Array];
  assert.equal(typeof ctx.ArrayBuffer.prototype.resize,"function",path);
  assert.deepEqual(Array.from(ctx.nonClampedIntArrayConstructors),numeric,path);
  assert.deepEqual(Array.from(ctx.bigIntArrayConstructors),bigint,path);
  const selected = Array.from(ctx.typedArrayCtorArgFactories).filter(f => f === ctx.makePassthrough);
  assert.equal(selected.length,1,path);
  return numeric.concat(bigint);
}

// The first execution uses unchanged intrinsics. In this separate realm the
// monitor observes each conversion, the two view identities and their byte range.
function extra(ctx,path,{kind}) {
  const constructors = layout(ctx,path);
  const clean = noFailure(ctx,path);
  const values = kind === "load" ? [] : kind === "compareExchange" ?
    ["10","0"] : [kind === "xor" ? "0" : "10"];
  const Type = ctx.TypeError, Range = ctx.RangeError;
  const buffers = new Set(),indices = new Set();
  let fixed,auto,buffer,count=0;
  const originals = ctx.Atomics;
  const ByteView = ctx.Uint8Array;
  function checkZero() {
    for (const byte of new ByteView(buffer)) assert.equal(byte,0,path);
  }
  originals[kind] = new Proxy(originals[kind],{
    apply(fn,self,args) {
      assert.equal(self,originals,path);
      assert.equal(args.length,values.length+2,path);
      for (let i=0;i<values.length;i++) assert.equal(args[i+2],values[i],path);
      const [view,index] = args;
      const i = Math.floor(count/5), j = count%5;
      const ctor = constructors[i];
      assert.ok(ctor,path);
      const w = ctor.BYTES_PER_ELEMENT;
      const before = [4*w,4*w-1,2*w-1,4*w,4*w][j];
      const after = [4*w-1,2*w-1,w-1,4*w,4*w][j];
      const at = [1,1,0,1,3][j];
      assert.equal(Object.getPrototypeOf(view),ctor.prototype,path);
      if (j === 0) {
        fixed=view;
        buffer=view.buffer;
        assert.ok(!buffers.has(buffer),path);
        buffers.add(buffer);
        assert.equal(Object.getPrototypeOf(buffer),ctx.ArrayBuffer.prototype,path);
        assert.equal(buffer.resizable,true,path);
        assert.equal(buffer.maxByteLength,4*w,path);
      } else if (j === 1) {
        auto=view;
        assert.notEqual(auto,fixed,path);
      }
      assert.equal(view,j === 0 || j === 3 ? fixed : auto,path);
      assert.equal(view.byteOffset,view === fixed ? 2*w : 0,path);
      assert.equal(view.length,[2,3,1,2,4][j],path);
      assert.equal(view.buffer,buffer,path);
      assert.equal(buffer.byteLength,before,path);
      if (j < 4) checkZero();
      assert.deepEqual(Object.keys(index),["valueOf"],path);
      assert.ok(!indices.has(index),path);
      indices.add(index);
      let calls=0;
      index.valueOf=new Proxy(index.valueOf,{
        apply(callback,receiver,argv) {
          assert.equal(receiver,index,path);
          assert.equal(argv.length,0,path);
          assert.equal(++calls,1,path);
          assert.equal(buffer.byteLength,before,path);
          const result=Reflect.apply(callback,receiver,argv);
          assert.equal(result,at,path);
          assert.equal(buffer.byteLength,after,path);
          return result;
        }
      });
      const checkSize = () => {
        assert.equal(calls,1,path);
        assert.equal(buffer.byteLength,after,path);
        assert.equal(fixed.length,j < 3 ? 0 : 2,path);
        if (j > 0) assert.equal(auto.length,[0,1,0,4,4][j],path);
      };
      if (j < 3) {
        try { Reflect.apply(fn,self,args); }
        catch (e) {
          assert.equal(Object.getPrototypeOf(e),j === 0 ? Type.prototype : Range.prototype,path);
          checkSize();
          checkZero();
          count++;
          throw e;
        }
        assert.fail("expected shrink rejection in "+path);
      }
      const signed = i < 3 || i === 6;
      function lane(n) {
        const v = (signed ? BigInt.asIntN : BigInt.asUintN)(w*8,BigInt(n));
        return i < 6 ? Number(v) : v;
      }
      function contents(n) {
        if (n === 0) return lane(0);
        switch (kind) {
          case "store": case "exchange": case "or": return lane(10);
          case "add": return lane(10*n);
          case "sub": return lane(-10*n);
          case "load": case "and": case "compareExchange": case "xor": return lane(0);
          default: assert.fail("unknown Atomics method in "+path);
        }
      }
      const old = contents(j-3);
      assert.equal(view[at],old,path);
      const answer = Reflect.apply(fn,self,args);
      checkSize();
      assert.equal(answer,kind === "store" ? lane(10) : old,path);
      assert.equal(fixed[1],contents(j-2),path);
      assert.equal(auto[3],fixed[1],path);
      for (let k=0;k<3;k++) assert.equal(auto[k],lane(0),path);
      count++;
      return answer;
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(count,40,path);
    assert.equal(buffers.size,8,path);
    assert.equal(indices.size,count,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const ctors = layout(ctx,path);
  const Type = ctx.TypeError, Range = ctx.RangeError;
  const checks = literalProbes(ctx,path);
  const clean = noFailure(ctx,path);
  return result => {
    clean();
    assert.equal(result,undefined,path);
    for (let i=0;i<ctors.length;i++) {
      checks.truth("testAtomicsIndexRevalidation requires ArrayBuffer resizing");
      checks.throws(Type,"shrink fixed-length TypedArray buffer");
      checks.same(1,"fixed-length TypedArray buffer shrinker must be called");
      checks.throws(Range,"shrink auto-length TypedArray buffer to just under 2 elements");
      checks.same(1,"first auto-length TypedArray buffer shrinker must be called");
      checks.throws(Range,"shrink auto-length TypedArray buffer to just under 1 element");
      checks.same(1,"second auto-length TypedArray buffer shrinker must be called");
    }
    checks.finish(spec.probes);
    trace(row,mode,spec,source,fresh => extra(fresh,path,spec));
  };
}

export const atomicRevalidate = makeObserver(select(cases,"atomicRevalidate"),monitor);
