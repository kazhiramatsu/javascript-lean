import assert from "node:assert/strict";
import { checkArray } from "./resize-slice.mjs";

// Each constructor sees the same four views through all five sizes.
// The four arrays saved in the first round are inspected again at
// zero length. Track identity so a fresh copy cannot satisfy this check.
const sizes = [4,3,1,0,6];

function expected(size,kind) {
  const offset = (kind % 2) * 2;
  const fixed = kind < 2;
  const limit = fixed ? (size < 4 ? 0 : 4) : size;
  const length = Math.max(0,limit - offset);
  return Array.from({length},(_,i) => size === 6 ? 0 : i + offset);
}

export function observeSaved(ctx,path,roster) {
  const buffers = new Set(), views = new Set(), copies = new Set();
  const saved = [], order = [];
  let calls = 0, converted = 0, resized = 0, active, pending;
  const methods = ctx.Array.prototype, blocks = ctx.ArrayBuffer.prototype;
  methods.slice = new Proxy(methods.slice,{
    apply(fn,self,args) {
      if (!ArrayBuffer.isView(self)) return Reflect.apply(fn,self,args);
      assert.equal(args.length,0,path);
      assert.equal(pending,undefined,path);
      const index = Math.floor(calls/20);
      const C = roster[index], round = Math.floor((calls%20)/4), kind = calls%4;
      assert.ok(C,path);
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(resized,index*4 + round,path);
      assert.equal(converted,index*24 + calls%20 + (round === 4 ? 4 : 0),path);
      if (round === 0) {
        if (kind === 0) {
          active = self.buffer;
          assert.ok(!buffers.has(active),path);
          buffers.add(active);
          assert.equal(active.maxByteLength,8*C.BYTES_PER_ELEMENT,path);
        }
        assert.ok(!views.has(self),path);
        views.add(self);
        order[kind] = self;
      }
      assert.equal(self,order[kind],path);
      assert.equal(self.buffer,active,path);
      const size = sizes[round], values = expected(size,kind);
      assert.equal(active.byteLength,size*C.BYTES_PER_ELEMENT,path);
      assert.equal(self.length,values.length,path);
      assert.equal(self.byteOffset,values.length ? (kind%2)*2*C.BYTES_PER_ELEMENT : 0,path);
      const result = Reflect.apply(fn,self,args);
      checkArray(ctx,path,result,values,C.name.includes("Big"));
      assert.ok(!copies.has(result),path);
      copies.add(result);
      pending = {result,values};
      if (round === 0) saved[kind] = pending;
      calls++;
      return result;
    },
  });
  ctx.ToNumbers = new Proxy(ctx.ToNumbers,{
    apply(fn,self,args) {
      const index = Math.floor(converted/24), slot = converted%24;
      const reuse = 16 <= slot && slot < 20;
      const entry = reuse ? saved[slot-16] : pending;
      assert.ok(entry && args.length === 1,path);
      assert.equal(args[0],entry.result,path);
      if (reuse) {
        assert.equal(pending,undefined,path);
        assert.equal(active.byteLength,0,path);
        checkArray(ctx,path,args[0],entry.values,roster[index].name.includes("Big"));
      }
      const answer = Reflect.apply(fn,self,args);
      checkArray(ctx,path,answer,entry.values,false);
      pending = undefined;
      converted++;
      return answer;
    },
  });
  blocks.resize = new Proxy(blocks.resize,{
    apply(fn,self,args) {
      const index = Math.floor(resized/4), round = resized%4+1;
      assert.equal(self,active,path);
      assert.equal(calls,index*20 + round*4,path);
      assert.equal(converted,index*24 + round*4 + (round === 4 ? 4 : 0),path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],sizes[round]*roster[index].BYTES_PER_ELEMENT,path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,args[0],path);
      resized++;
      return value;
    },
  });
  return () => {
    assert.equal(calls,20*roster.length,path);
    assert.equal(converted,24*roster.length,path);
    assert.equal(resized,4*roster.length,path);
    assert.equal(buffers.size,roster.length,path);
    assert.equal(views.size,4*roster.length,path);
    assert.equal(copies.size,calls,path);
    assert.equal(pending,undefined,path);
  };
}
