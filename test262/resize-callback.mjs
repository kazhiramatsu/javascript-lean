import assert from "node:assert/strict";

// The iterator bound is fixed by LengthOfArrayLike at method entry. Each
// element check sees the current typed array witness. An out-of-bounds
// fixed view has no indices, even below the new byte length.
export function callbackPlan(method,grow) {
  const find = method.startsWith("find");
  const backwards = method.startsWith("findLast") || method === "reduceRight";
  const shapes = [[true,0,2], [true,2,1], [false,0,2], [false,2,1]];
  if (!grow && ["findLastIndex","reduceRight"].includes(method))
    shapes.splice(3,0,[false,0,1,2]);
  return shapes.map(([fixed,offset,trigger,size=grow ? 5 : 3]) => {
    const original = 4 - offset;
    const calls = [];
    for (let i=0; i<original; i++) {
      const index = backwards ? original-1-i : i;
      const extent = calls.length < trigger ? 4 : size;
      const missing = fixed ? extent < 4 : offset + index >= extent;
      if (!missing || find) calls.push(missing ? undefined : 2*(offset+index));
    }
    return { trigger, size, calls };
  });
}

// Called only in a fresh second realm after the original has succeeded.
// Check both sides of the helper, including BigInt to Number conversion.
export function observeCallbacks(ctx,path,roster) {
  const method = path.split("/").at(-2);
  const steps = callbackPlan(method,path.includes("-grow-"));
  const buffers = new Set(), logs = new Set();
  let current, created = 0, resizing = false;
  function complete() {
    if (!current) return;
    const { buffer, width, target, values, converted, changes } = current;
    assert.equal(changes,1,path);
    assert.equal(buffer.byteLength,target.size * width,path);
    assert.deepEqual([...values],target.calls,path);
    assert.equal(converted,method === "filter",path);
  }
  ctx.CreateRabForTest = new Proxy(ctx.CreateRabForTest,{
    apply(fn,self,args) {
      complete();
      const target = steps[Math.floor(created / roster.length)];
      const C = roster[created++ % roster.length];
      assert.ok(target,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],C,path);
      const width = C.BYTES_PER_ELEMENT;
      const buffer = Reflect.apply(fn,self,args);
      assert.equal(buffers.has(buffer),false,path);
      buffers.add(buffer);
      assert.equal(buffer.resizable,true,path);
      assert.equal(buffer.maxByteLength,8 * width,path);
      assert.equal(buffer.byteLength,4 * width,path);
      assert.deepEqual(Array.from(new C(buffer),Number),[0,2,4,6],path);
      current = { buffer, width, target, big:C.name.includes("Big"), changes:0, converted:false };
      return buffer;
    }
  });
  const proto = ctx.ArrayBuffer.prototype;
  proto.resize = new Proxy(proto.resize,{
    apply(fn,self,args) {
      assert.ok(resizing && current && current.changes === 0,path);
      assert.equal(self,current.buffer,path);
      assert.equal(current.values.length,current.target.trigger,path);
      assert.deepEqual([...args],[current.width * current.target.size],path);
      current.changes++;
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.CollectValuesAndResize = new Proxy(ctx.CollectValuesAndResize,{
    apply(fn,self,args) {
      assert.ok(current && !resizing,path);
      const { target, width, big } = current;
      const [value,values,buffer,trigger,bytes] = args;
      assert.equal(args.length,5,path);
      assert.equal(buffer,current.buffer,path);
      assert.equal(trigger,target.trigger,path);
      assert.equal(bytes,target.size * width,path);
      if (!current.values) {
        assert.ok(Array.isArray(values) && values.length === 0 && !logs.has(values),path);
        logs.add(values);
        current.values = values;
      }
      assert.equal(values,current.values,path);
      const i = values.length;
      assert.ok(i < target.calls.length,path);
      const n = target.calls[i];
      assert.equal(value,big && n !== undefined ? BigInt(n) : n,path);
      assert.equal(buffer.byteLength,i < trigger ? 4 * width : bytes,path);
      resizing = i+1 === trigger;
      try {
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        assert.deepEqual([...values],target.calls.slice(0,i+1),path);
        assert.equal(buffer.byteLength,i+1 < trigger ? 4 * width : bytes,path);
        return result;
      } finally {
        resizing = false;
      }
    }
  });
  ctx.ToNumbers = new Proxy(ctx.ToNumbers,{
    apply(fn,self,args) {
      assert.ok(method === "filter" && current && !current.converted,path);
      assert.ok(args.length === 1 && Array.isArray(args[0]) && args[0].length === 0,path);
      assert.equal(current.values.length,current.target.calls.length,path);
      const result = Reflect.apply(fn,self,args);
      assert.ok(Array.isArray(result) && result !== args[0] && result.length === 0,path);
      current.converted = true;
      return result;
    }
  });
  return () => {
    complete();
    assert.equal(created,steps.length * roster.length,path);
    assert.equal(logs.size,created,path);
  };
}
