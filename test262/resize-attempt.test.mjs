import test from "node:test";
import assert from "node:assert/strict";
import { scriptContext } from "./realm.mjs";
import { attemptMethod, attemptMetadata, attempts } from "./resize-attempt.mjs";

test("both goals, helper order and receiver family must match", () => {
  const path = "test/built-ins/Array/prototype/map/callbackfn-resize-arraybuffer.js";
  const includes = ["testTypedArray.js","compareArray.js"];
  const row = {path,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
    features:["TypedArray","resizable-arraybuffer"],includes,harness:["assert.js","sta.js",...includes]};
  assert.equal(attemptMethod(path),"map");
  assert.equal(attemptMethod(path.replace("Array","TypedArray")),null);
  attemptMetadata(row);
  for (const edit of [{path:path+"x"},{includes:[...includes].reverse()},{flags:["noStrict"]},
                      {features:[]},{harness:row.harness.slice(1)},{modes:["strict"]}])
    assert.throws(()=>attemptMetadata({...row,...edit}));
});

test("two independent resize failures preserve the previous bytes", () => {
  for (const a of [true,false]) for (const b of [true,false]) {
    const ctx = scriptContext();
    const types = [ctx.Float64Array,ctx.Float32Array,...(ctx.Float16Array ? [ctx.Float16Array] : []),
      ctx.Int32Array,ctx.Int16Array,ctx.Int8Array,ctx.Uint32Array,ctx.Uint16Array,ctx.Uint8Array,
      ctx.Uint8ClampedArray];
    ctx.typedArrayConstructors = types;
    const finish = attempts(ctx,"reduceRight",a,b);
    assert.throws(finish);
    for (const C of types) {
      const width = C.BYTES_PER_ELEMENT;
      const buf = new ctx.ArrayBuffer(3*width,{maxByteLength:3*width});
      const bytes = new ctx.Uint8Array(buf);
      bytes.fill(7);
      for (const [succeed,n] of [[a,1],[b,3]]) {
        const before = [...bytes];
        if (succeed) buf.resize(n * width);
        else {
          assert.throws(()=>buf.resize(n * width),ctx.RangeError);
          assert.deepEqual([...bytes],before);
        }
      }
    }
    finish();
  }
});
