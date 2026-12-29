import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";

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

const helpers = new Map([...scripts,
  ["testAtomics.js","b8a4586e68cd3af01d1297c1ed19f82c59438c731bf847b3325f81ca4b801f33"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

export const atomicRevalidatePaths = Object.freeze([...cases.keys()]);
export const atomicRevalidateDifference = path => cases.has(path);

export function validateAtomicRevalidate(row,profile) {
  const spec = cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],
     ["ArrayBuffer","Atomics","TypedArray","resizable-arraybuffer"],
     ["testAtomics.js","testTypedArray.js"],[...helpers.keys()]],row.path);
}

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

const first = "shrink fixed-length TypedArray buffer";
const second = "shrink auto-length TypedArray buffer to just under 2 elements";
const mismatch = second+" Expected a RangeError but got a TypeError";
const failure = mismatch+" (Testing with Int32Array and makePassthrough.)";

function realm(harness) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const [name,digest] of helpers) {
    const body = harness.get(name);
    assert.equal(typeof body,"string",name);
    assert.equal(sha256(body),digest,name);
    new Script(body,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

function checkError(e,ctor,path) {
  assert.ok(e instanceof ctor,path);
  assert.equal(Object.getPrototypeOf(e),ctor.prototype,path);
  assert.equal(e.constructor,ctor,path);
}

export function observeAtomicRevalidate({row,source,profile},harness) {
  const {path} = row;
  validateAtomicRevalidate(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(text,{filename:path});
    function run(ctx) {
      const TestError = ctx.Test262Error;
      try { script.runInContext(ctx,{timeout:1000}); }
      catch (e) {
        checkError(e,TestError,path);
        assert.equal(e.message,failure,path);
        return e;
      }
      assert.fail("Review the Atomics revalidation disagreement for "+path+" ("+mode+")");
    }
    const plain = realm(harness);
    const original = run(plain);
    const diagnostic = realm(harness);
    assert.notEqual(plain.Test262Error,diagnostic.Test262Error,path);
    const finish = install(diagnostic,path,cases.get(path).kind);
    const observed = run(diagnostic);
    assert.equal(observed.message,original.message,path);
    finish(observed);
  }
  return row.modes.length;
}

// The original Script aborts inside the first constructor's second throws
// assertion. Require that exact prefix and never advance to the later stages.
function install(ctx,path,kind) {
  const ctors = layout(ctx,path);
  const {TypeError:Type,RangeError:Range,Test262Error:Test,Atomics:ops,Uint8Array:Bytes} = ctx;
  const values = kind === "load" ? [] : kind === "compareExchange" ?
    ["10","0"] : [kind === "xor" ? "0" : "10"];
  let fixed,auto,buffer,inner;
  const log = [], indices = new Set(), errors = [];
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      log.push("constructors");
      assert.equal(args.length,3,path);
      assert.deepEqual(Array.from(args[1]),ctors,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      args[0] = new Proxy(args[0],{
        apply(callback,receiver,pair) {
          log.push("Int32Array");
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],ctors[0],path);
          assert.equal(pair[1].name,"bound makePassthrough",path);
          return Reflect.apply(callback,receiver,pair);
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      log.push("once");
      assert.deepEqual([...args],[1,1,"fixed-length TypedArray buffer shrinker must be called"],path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      const i = errors.length;
      log.push("throws"+i);
      assert.equal(args.length,3,path);
      assert.equal(args[0],i === 0 ? Type : Range,path);
      assert.equal(args[2],i === 0 ? first : second,path);
      try {
        const value = Reflect.apply(fn,self,args);
        assert.equal(i,0,path);
        assert.equal(value,undefined,path);
        return value;
      } catch (e) {
        assert.equal(i,1,path);
        checkError(e,Test,path);
        assert.equal(e.message,mismatch,path);
        inner=e;
        log.push("mismatch");
        throw e;
      }
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      log.push("resizable");
      assert.deepEqual([...args],[true,"testAtomicsIndexRevalidation requires ArrayBuffer resizing"],path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      const i = errors.length;
      log.push("resize"+i);
      assert.equal(self,buffer,path);
      assert.deepEqual([...args],[i === 0 ? 15 : 7],path);
      assert.equal(buffer.byteLength,i === 0 ? 16 : 15,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(buffer.byteLength,args[0],path);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  ops[kind] = new Proxy(ops[kind],{
    apply(fn,self,args) {
      const i = errors.length;
      log.push("operation"+i);
      assert.ok(i < 2,path);
      assert.equal(self,ops,path);
      assert.equal(args.length,values.length+2,path);
      assert.deepEqual([...args].slice(2),values,path);
      const [view,index]=args;
      assert.equal(Object.getPrototypeOf(view),ctors[0].prototype,path);
      if (i === 0) {
        fixed=view;
        buffer=view.buffer;
        assert.equal(Object.getPrototypeOf(buffer),ctx.ArrayBuffer.prototype,path);
        assert.equal(buffer.maxByteLength,16,path);
        assert.equal(buffer.resizable,true,path);
      } else {
        auto=view;
        assert.notEqual(auto,fixed,path);
        assert.equal(view.buffer,buffer,path);
      }
      assert.equal(view.byteOffset,i === 0 ? 8 : 0,path);
      assert.equal(view.length,i === 0 ? 2 : 3,path);
      assert.equal(buffer.byteLength,i === 0 ? 16 : 15,path);
      assert.deepEqual(Object.keys(index),["valueOf"],path);
      indices.add(index);
      index.valueOf = new Proxy(index.valueOf,{
        apply(hook,receiver,argv) {
          log.push("coerce"+i);
          assert.equal(receiver,index,path);
          assert.equal(argv.length,0,path);
          const n = Reflect.apply(hook,receiver,argv);
          assert.equal(n,1,path);
          assert.equal(buffer.byteLength,i === 0 ? 15 : 7,path);
          assert.equal(fixed.length,0,path);
          if (i === 1) assert.equal(auto.length,1,path);
          log.push("one"+i);
          return n;
        }
      });
      try { Reflect.apply(fn,self,args); }
      catch (e) {
        checkError(e,Type,path);
        assert.equal(typeof e.message,"string",path);
        assert.ok(e.message.length > 0,path);
        assert.equal(buffer.byteLength,i === 0 ? 15 : 7,path);
        for (const b of new Bytes(buffer)) assert.equal(b,0,path);
        errors.push(e);
        log.push("TypeError"+i);
        throw e;
      }
      assert.fail("Expected the indexed access to fail in "+path);
    }
  });
  return observed => {
    assert.equal(observed,inner,path);
    assert.deepEqual(log,["constructors","Int32Array","resizable",
      "throws0","operation0","coerce0","resize0","one0","TypeError0","once",
      "throws1","operation1","coerce1","resize1","one1","TypeError1","mismatch"],path);
    assert.equal(indices.size,2,path);
    assert.equal(errors.length,2,path);
    assert.notEqual(errors[0],errors[1],path);
    assert.equal(buffer.byteLength,7,path);
    assert.equal(fixed.length,0,path);
    assert.equal(auto.length,1,path);
    assert.equal(auto[0],0,path);
  };
}
