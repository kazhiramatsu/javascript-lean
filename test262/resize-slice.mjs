import assert from "node:assert/strict";

// Each group owns a fresh buffer. An absent start identifies the
// object in the first argument. null in the output denotes a hole
// before ToNumbers reads the missing property as undefined.
const growth = [
  { steps: [[4, null, 0, [1,2,3,4]]] },
  { steps: [[4, 4, 5, []], [6, 3, 5, [4,0]]] },
];
const shrinkage = [
  { fixed: true, steps: [[4, null, 0, [null,null,null,null]], [0, null, 0, []]] },
  { steps: [[4, null, 0, [1,2,null,null]], [2, null, 0, [1,2]]] },
  { fixed: true, steps: [[4, 2, 3, [null]], [0, 2, 3, []]] },
  { steps: [[4, 1, 3, [2,null]], [2, 1, 3, [2]]] },
];

export function checkArray(ctx,path,array,slots,big) {
  assert.ok(Array.isArray(array),path);
  assert.equal(Object.getPrototypeOf(array),ctx.Array.prototype,path);
  assert.equal(array.length,slots.length,path);
  for (const [index,x] of slots.entries()) {
    assert.equal(Object.hasOwn(array,index),x !== null,path);
    assert.equal(array[index],x === null ? undefined : big ? BigInt(x) : x,path);
  }
}

// Only a second realm is instrumented. Inspect the native slice
// result before the pinned helper converts BigInts and fills holes.
export function observeSlice(ctx,path,roster) {
  const grow = path.endsWith("-grow.js");
  const target = grow ? 6 : 2;
  const plan = (grow ? growth : shrinkage).flatMap(({fixed,steps}) =>
    roster.flatMap(C => steps.map(([length,start,coerced,slots],index) =>
      ({C,fixed,length,start,coerced,slots,index}))));
  const buffers = new Set(), results = new Set();
  let calls = 0, conversions = 0, current, active, pending;
  const blocks = ctx.ArrayBuffer.prototype;
  blocks.resize = new Proxy(blocks.resize,{
    apply(fn,self,args) {
      assert.ok(active?.converting && !active.resized,path);
      assert.equal(self,current.buffer,path);
      const bytes = target * active.C.BYTES_PER_ELEMENT;
      assert.equal(args.length,1,path);
      assert.equal(args[0],bytes,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,bytes,path);
      active.resized = true;
      return result;
    },
  });
  const methods = ctx.Array.prototype;
  methods.slice = new Proxy(methods.slice,{
    apply(fn,self,args) {
      if (!ArrayBuffer.isView(self)) return Reflect.apply(fn,self,args);
      assert.ok(!active && !pending && calls < plan.length,path);
      const item = plan[calls++];
      const { C,fixed,length,start,coerced,slots,index } = item;
      if (!index) {
        assert.ok(!buffers.has(self.buffer),path);
        buffers.add(self.buffer);
        current = self;
        assert.equal(self.buffer.byteLength,4*C.BYTES_PER_ELEMENT,path);
        assert.equal(self.buffer.maxByteLength,8*C.BYTES_PER_ELEMENT,path);
      }
      assert.equal(self,current,path);
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(self.length,length,path);
      assert.equal(args.length,start === null ? 1 : 2,path);
      if (start !== null) assert.equal(args[0],start,path);
      const operand = args.at(-1);
      const convert = operand.valueOf;
      active = { C, converting:false, resized:false };
      operand.valueOf = new Proxy(convert,{
        apply(valueOf,receiver,params) {
          assert.equal(receiver,operand,path);
          assert.equal(params.length,0,path);
          assert.ok(!active.converting && !active.resized,path);
          active.converting = true;
          const value = Reflect.apply(valueOf,receiver,params);
          assert.equal(value,coerced,path);
          assert.ok(active.resized,path);
          active.converting = false;
          return value;
        },
      });
      let result;
      try {
        result = Reflect.apply(fn,self,args);
      } finally {
        operand.valueOf = convert;
      }
      assert.ok(active.resized && !active.converting,path);
      assert.equal(self.length,fixed ? 0 : target,path);
      assert.ok(!results.has(result),path);
      results.add(result);
      checkArray(ctx,path,result,slots,C.name.includes("Big"));
      active = undefined;
      pending = {result,slots};
      return result;
    },
  });
  ctx.ToNumbers = new Proxy(ctx.ToNumbers,{
    apply(fn,self,args) {
      assert.ok(pending && !active,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],pending.result,path);
      const result = Reflect.apply(fn,self,args);
      checkArray(ctx,path,result,pending.slots.map(x => x === null ? undefined : x),false);
      pending = undefined;
      conversions++;
      return result;
    },
  });
  return () => {
    assert.equal(calls,plan.length,path);
    assert.equal(conversions,calls,path);
    assert.equal(results.size,calls,path);
    assert.equal(buffers.size,roster.length*(grow ? 2 : 4),path);
    assert.ok(!active && !pending,path);
  };
}
