import assert from "node:assert/strict";
import { createHash } from "node:crypto";

const methods = ["every","filter","find","findIndex","findLast","findLastIndex","forEach",
  "map","reduce","reduceRight","some"];
const hashes = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

export function attemptMethod(path) {
  const m = path.split("/").at(-2);
  return methods.includes(m) && path === "test/built-ins/Array/prototype/"+m+
    "/callbackfn-resize-arraybuffer.js" ? m : null;
}

export function typedAttemptMethod(path) {
  const m = path.split("/").at(-2);
  return methods.includes(m) && path === "test/built-ins/TypedArray/prototype/"+m+
    "/callbackfn-resize.js" ? m : null;
}

export function attemptMetadata(row,profile = "iteratorAttempt") {
  assert.ok(profile === "typedAttempt" ? typedAttemptMethod(row.path) :
    profile === "iteratorAttempt" && attemptMethod(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["TypedArray","resizable-arraybuffer"],
     ["testTypedArray.js","compareArray.js"],[...hashes.keys()]],row.path);
}

// The very first run in the driver remains unmodified. Each additional
// realm has its own pair of allocation outcomes. The error paths here
// simulate an unsuccessful resize without touching the existing bytes.
export function attemptPlan(row,source,harness,profile = "iteratorAttempt") {
  attemptMetadata(row,profile);
  const typed = profile === "typedAttempt";
  const name = typed ? typedAttemptMethod(row.path) : attemptMethod(row.path);
  assert.equal(createHash("sha256").update(source).digest("hex"),row.sha256,row.path);
  for (const [name,hash] of hashes)
    assert.equal(createHash("sha256").update(harness.get(name)).digest("hex"),hash,name);
  return (fresh,script,completion) => {
    for (const first of [true,false]) for (const second of [true,false]) {
      const ctx = fresh();
      const finish = attempts(ctx,name,first,second,typed);
      assert.equal(script.runInContext(ctx,{timeout:1000}),completion,row.path);
      finish();
    }
  };
}

export function attempts(ctx,method,first,second,typed=false) {
  const limit = method.startsWith("reduce") ? 3 : 4;
  const small = method.startsWith("findLast") || method === "reduceRight" ? 1 : 2;
  const roster = ["Float64Array","Float32Array",...(ctx.Float16Array ? ["Float16Array"] : []),
    "Int32Array","Int16Array","Int8Array","Uint32Array","Uint16Array","Uint8Array","Uint8ClampedArray"];
  assert.deepEqual(Array.from(ctx.typedArrayConstructors),roster.map(n=>ctx[n]),method);
  const ErrorCtor = ctx.RangeError;
  const proto = ctx.ArrayBuffer.prototype;
  const trace = [];
  proto.resize = new Proxy(proto.resize,{
    apply(fn,buffer,args) {
      const ok = trace.length % 2 === 0 ? first : second;
      const event = { buffer, args:[...args], before:buffer.byteLength, max:buffer.maxByteLength };
      trace.push(event);
      if (!ok) {
        event.after = buffer.byteLength;
        throw new ErrorCtor("resize allocation failed");
      }
      const result = Reflect.apply(fn,buffer,args);
      event.after = buffer.byteLength;
      return result;
    }
  });
  const direct = typed ? directCalls(ctx,method,first,second,roster,small,limit,trace) : null;
  // The source intentionally catches exceptions. Check the trace outside
  // that catch, so a failed observation cannot look like an allocation error.
  return () => {
    direct?.();
    assert.equal(trace.length,roster.length * 2,method);
    const used = new Set();
    for (const [i,name] of roster.entries()) {
      const a = trace[2*i], b = trace[2*i+1];
      const width = ctx[name].BYTES_PER_ELEMENT;
      assert.ok(a.buffer.resizable && !used.has(a.buffer),method);
      used.add(a.buffer);
      assert.equal(a.buffer,b.buffer,method);
      assert.deepEqual(a.args,[small*width],method);
      assert.deepEqual(b.args,[limit*width],method);
      const mid = first ? small : 3;
      assert.deepEqual([a.max,b.max,a.before,a.after,b.before,b.after,a.buffer.byteLength],
        [limit,limit,3,mid,mid,second ? limit : mid,second ? limit : mid].map(n=>n*width),method);
    }
  };
}

// The original assertions and the resize trace are checked separately.
// Inspect direct typed calls only. A missing integer index still calls
// the function with undefined after a successful shrink.
function directCalls(ctx,method,first,second,roster,small,limit,trace) {
  const typed = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const folded = method.startsWith("reduce");
  const backwards = method.startsWith("findLast") || method === "reduceRight";
  const map = method === "map", filter = method === "filter";
  const callbacks = new Set();
  let issued = 0, sample;
  typed[method] = new Proxy(typed[method],{
    apply(fn,receiver,args) {
      const place = issued++;
      const grow = place % 2 === 1;
      const name = roster[Math.floor(place/2)];
      assert.ok(name,method);
      const C = ctx[name];
      const size = grow && first ? small : 3;
      const after = grow ? (second ? limit : size) : (first ? small : size);
      assert.equal(Object.getPrototypeOf(receiver),C.prototype,method);
      if (grow) assert.equal(receiver,sample,method);
      else sample = receiver;
      assert.equal(receiver.length,size,method);
      assert.equal(receiver.byteOffset,0,method);
      assert.equal(trace.length,place,method);
      assert.equal(args.length,folded ? 2 : 1,method);
      assert.equal(typeof args[0],"function",method);
      assert.ok(!callbacks.has(args[0]),method);
      callbacks.add(args[0]);
      if (folded) assert.equal(args[1],262,method);
      const indices = [], values = [];
      let accumulator = args[1];
      const check = new Proxy(args[0],{
        apply(callback,self,params) {
          const i = indices.length;
          assert.ok(i < size,method);
          assert.equal(self,undefined,method);
          assert.equal(params.length,folded ? 4 : 3,method);
          if (folded) assert.equal(params[0],accumulator,method);
          assert.equal(params.at(-1),receiver,method);
          const index = backwards ? size-1-i : i;
          const value = index < (i ? after : size) ? 0 : undefined;
          assert.equal(params.at(-2),index,method);
          assert.equal(params.at(-3),value,method);
          assert.equal(receiver.length,i ? after : size,method);
          assert.equal(trace.length,i ? place+1 : place,method);
          const answer = Reflect.apply(callback,self,params);
          // Outside the source's try. A throwing observation must not
          // accidentally select a valid catch arm.
          assert.equal(trace.length,place+1,method);
          assert.equal(trace[place].buffer,receiver.buffer,method);
          assert.equal(receiver.length,after,method);
          const expected = map || folded ? index : method === "forEach" ? undefined :
            method === "every" || filter;
          assert.equal(answer,expected,method);
          accumulator = answer;
          indices.push(index);
          values.push(value);
          return answer;
        },
      });
      const result = Reflect.apply(fn,receiver,[check,...args.slice(1)]);
      assert.equal(indices.length,size,method);
      if (map || filter) {
        assert.notEqual(result.buffer,receiver.buffer,method);
        assert.equal(Object.getPrototypeOf(result),C.prototype,method);
        const expected = map ? indices : values.map(x =>
          x === undefined && name.startsWith("Float") ? NaN : 0);
        assert.deepEqual(Array.from(result),expected,method);
      } else {
        const expected = folded ? accumulator : method === "every" ? true :
          method === "some" ? false : method.endsWith("Index") ? -1 : undefined;
        assert.equal(result,expected,method);
      }
      return result;
    },
  });
  return () => assert.equal(issued,roster.length*2,method);
}
