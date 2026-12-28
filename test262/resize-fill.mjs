import assert from "node:assert/strict";

// The helper converts a BigInt fill value before calling the Array
// method. All other resizes happen during the method on a live view.
export function observeFill(ctx,path,roster) {
  const buffers = new Set(), views = new Set(), objects = new Set();
  const blocks = ctx.ArrayBuffer.prototype, methods = ctx.Array.prototype;
  let calls = 0, conversions = 0, early = 0, shrinking, active;
  const before = () => calls < roster.length && roster[calls].name.includes("Big");
  function zero(buffer,length) {
    assert.equal(buffer.byteLength,length,path);
    assert.deepEqual(new Uint8Array(buffer),new Uint8Array(length),path);
  }
  blocks.resize = new Proxy(blocks.resize,{
    apply(fn,self,args) {
      const C = roster[calls%roster.length];
      const bytes = C.BYTES_PER_ELEMENT;
      assert.ok(calls < 3*roster.length && !buffers.has(self),path);
      assert.equal(shrinking,undefined,path);
      buffers.add(self);
      if (before()) {
        assert.equal(active,undefined,path);
        early++;
      } else {
        assert.equal(active?.buffer,self,path);
        assert.equal(active.length,4,path);
      }
      assert.deepEqual(Array.from(args),[2*bytes],path);
      assert.equal(self.maxByteLength,8*bytes,path);
      zero(self,4*bytes);
      const result = Reflect.apply(fn,self,args);
      if (active) assert.equal(active.length,0,path);
      zero(self,2*bytes);
      shrinking = self;
      return result;
    },
  });
  methods.fill = new Proxy(methods.fill,{
    apply(fn,self,args) {
      if (!ArrayBuffer.isView(self)) return Reflect.apply(fn,self,args);
      const C = roster[calls%roster.length];
      const slot = Math.floor(calls/roster.length);
      const big = C.name.includes("Big");
      assert.ok(slot < 3 && !views.has(self),path);
      views.add(self);
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(active,undefined,path);
      assert.equal(shrinking,before() ? self.buffer : undefined,path);
      assert.equal(self.length,before() ? 0 : 4,path);
      const expected = [big ? 3n : 3,1,2];
      const n = conversions;
      if (!before()) {
        const value = args[slot], scalar = expected[slot];
        assert.ok(value && !objects.has(value) && Object.hasOwn(value,"valueOf"),path);
        objects.add(value);
        value.valueOf = new Proxy(value.valueOf,{
          apply(get,receiver,params) {
            assert.equal(receiver,value,path);
            assert.equal(active,self,path);
            assert.equal(params.length,0,path);
            assert.equal(conversions++,n,path);
            const result = Reflect.apply(get,receiver,params);
            assert.equal(result,scalar,path);
            return result;
          },
        });
        expected[slot] = value;
      }
      assert.deepEqual(Array.from(args),expected,path);
      active = self;
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,self,path);
      assert.equal(conversions,n + (before() ? 0 : 1),path);
      assert.equal(shrinking,self.buffer,path);
      assert.equal(self.length,0,path);
      zero(self.buffer,2*C.BYTES_PER_ELEMENT);
      active = shrinking = undefined;
      calls++;
      return result;
    },
  });
  return () => {
    assert.equal(calls,3*roster.length,path);
    assert.equal(buffers.size,calls,path);
    assert.equal(early,roster.filter(C => C.name.includes("Big")).length,path);
    assert.equal(conversions+early,calls,path);
    assert.equal(shrinking,undefined,path);
  };
}
