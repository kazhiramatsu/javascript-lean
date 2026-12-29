import assert from "node:assert/strict";

// Only the second realm is instrumented. Preserve ArrayAtHelper's
// borrowed path by default. TypedArrayAtHelper validates directly.
export function observeAt(ctx,path,roster,{typed=false}={}) {
  const coerced = path.endsWith("/coerced-index-resize.js");
  const sizes = [4,3,1,6];
  // fixed, fixed with offset, tracking, tracking with offset
  const orders = [[0,2,1,3],[0,1,2,3],[0,1,3,2],[0,2,1,3]];
  const buffers = new Set(), views = new Map();
  const methods = typed ? Object.getPrototypeOf(ctx.Int8Array.prototype) : ctx.Array.prototype;
  const blocks = ctx.ArrayBuffer.prototype;
  let calls = 0, converted = 0, resized = 0, current, nested, pending;
  let rejected = 0, waiting = false;
  const keep = ctx.Convert;
  ctx.Convert = new Proxy(keep,{
    apply(fn,self,args) {
      assert.ok((typed || !coerced) && waiting,path);
      assert.equal(converted+1+rejected,calls,path);
      waiting = false;
      assert.equal(args.length,1,path);
      assert.equal(args[0],pending,path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(value,typeof pending === "bigint" ? Number(pending) : pending,path);
      converted++;
      return value;
    }
  });
  blocks.resize = new Proxy(blocks.resize,{
    apply(fn,self,args) {
      assert.equal(current,self,path);
      assert.equal(args.length,1,path);
      if (coerced) {
        assert.ok(nested?.inside && !nested.resized,path);
        nested.resized = true;
        assert.equal(args[0],2,path);
      } else {
        const index = Math.floor(resized / 3), phase = resized % 3;
        assert.equal(calls,16*index+4*(phase+1),path);
        assert.equal(args[0],sizes[phase+1]*roster[index].BYTES_PER_ELEMENT,path);
      }
      const result = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,args[0],path);
      resized++;
      return result;
    }
  });
  methods.at = new Proxy(methods.at,{
    apply(fn,self,args) {
      if (!ArrayBuffer.isView(self)) return Reflect.apply(fn,self,args);
      assert.equal(waiting,false,path);
      const index = coerced ? calls % roster.length : Math.floor(calls/16);
      const C = roster[index], phase = Math.floor((calls%16)/4);
      assert.ok(C && self.constructor === C,path);
      const width = C.BYTES_PER_ELEMENT;
      if (coerced || calls % 16 === 0) {
        current = self.buffer;
        assert.ok(!buffers.has(current),path);
        buffers.add(current);
        assert.equal(current.byteLength,4*width,path);
        assert.equal(current.maxByteLength,8*width,path);
        views.clear();
      }
      assert.equal(self.buffer,current,path);
      assert.equal(args.length,1,path);
      if (coerced) {
        const fixed = calls < roster.length;
        assert.equal(self.length,4,path);
        assert.equal(self.byteOffset,0,path);
        const arg = args[0];
        nested = {inside:false,called:false,resized:false};
        arg.valueOf = new Proxy(arg.valueOf,{
          apply(fn,receiver,params) {
            assert.equal(receiver,arg,path);
            assert.equal(params.length,0,path);
            assert.ok(!nested.called,path);
            nested.called = nested.inside = true;
            const n = Reflect.apply(fn,receiver,params);
            nested.inside = false;
            assert.ok(nested.resized,path);
            assert.equal(n,fixed ? 0 : -1,path);
            return n;
          }
        });
        const value = Reflect.apply(fn,self,args);
        assert.ok(nested.called && nested.resized,path);
        assert.equal(self.length,fixed ? 0 : Math.floor(2/width),path);
        assert.equal(value,undefined,path);
        nested = undefined;
        pending = value;
        waiting = typed;
        calls++;
        return value;
      }
      assert.equal(args[0],-1,path);
      const size = sizes[phase], kind = orders[phase][calls%4], offset = 2*(kind%2);
      if (phase === 0) views.set(kind,self);
      assert.equal(views.get(kind),self,path);
      if (views.size === 4) assert.equal(new Set(views.values()).size,4,path);
      assert.equal(current.byteLength,size*width,path);
      const length = kind < 2 ? (size < 4 ? 0 : 4-offset) : Math.max(0,size-offset);
      assert.equal(self.length,length,path);
      assert.equal(self.byteOffset,length === 0 ? 0 : offset*width,path);
      const words = Array.from({length:size},(_,i) => {
        const n = size === 6 ? 0 : i;
        return C.name.includes("Big") ? BigInt(n) : n;
      });
      assert.deepEqual(Array.from(new C(current)),words,path);
      const invalid = size < (kind < 2 ? 4 : offset);
      if (typed && invalid) {
        try {
          Reflect.apply(fn,self,args);
        } catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          calls++;
          rejected++;
          throw error;
        }
        assert.fail("at accepted an invalid receiver: " + path);
      }
      pending = length ? words[offset+length-1] : undefined;
      const answer = Reflect.apply(fn,self,args);
      assert.equal(answer,pending,path);
      waiting = true;
      calls++;
      return answer;
    }
  });
  return completion => {
    if (typed) assert.equal(completion,undefined,path);
    assert.equal(waiting,false,path);
    assert.equal(calls,roster.length*(coerced ? 2 : 16),path);
    assert.equal(rejected,typed && !coerced ? roster.length*5 : 0,path);
    assert.equal(converted,coerced && !typed ? 0 : calls-rejected,path);
    assert.equal(resized,roster.length*(coerced ? 2 : 3),path);
    assert.equal(buffers.size,roster.length*(coerced ? 2 : 1),path);
    assert.equal(nested,undefined,path);
  };
}
