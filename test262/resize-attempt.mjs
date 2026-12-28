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

export function attemptMetadata(row) {
  assert.ok(attemptMethod(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["TypedArray","resizable-arraybuffer"],
     ["testTypedArray.js","compareArray.js"],[...hashes.keys()]],row.path);
}

// The very first run in the driver remains unmodified. Each additional
// realm has its own pair of allocation outcomes. The error paths here
// simulate an unsuccessful resize without touching the existing bytes.
export function attemptPlan(row,source,harness) {
  attemptMetadata(row);
  assert.equal(createHash("sha256").update(source).digest("hex"),row.sha256,row.path);
  for (const [name,hash] of hashes)
    assert.equal(createHash("sha256").update(harness.get(name)).digest("hex"),hash,name);
  return (fresh,script,completion) => {
    for (const first of [true,false]) for (const second of [true,false]) {
      const ctx = fresh();
      const finish = attempts(ctx,attemptMethod(row.path),first,second);
      assert.equal(script.runInContext(ctx,{timeout:1000}),completion,row.path);
      finish();
    }
  };
}

export function attempts(ctx,method,first,second) {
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
  // The source intentionally catches exceptions. Check the trace outside
  // that catch, so a failed observation cannot look like an allocation error.
  return () => {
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
