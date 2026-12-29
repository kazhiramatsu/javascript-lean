import assert from "node:assert/strict";

const root = "test/built-ins/TypedArray/prototype/";
const copyGrow = root+"copyWithin/coerced-target-start-grow.js";
const copyShrink = root+"copyWithin/coerced-target-start-end-shrink.js";
const fillSlots = root+"fill/coerced-value-start-end-resize.js";
const fillOne = root+"fill/absent-indices-computed-from-initial-length.js";
export function rangeProfile(path) {
  if (path === fillSlots) return "typedRABFill";
  if (path === fillOne) return "typedRABFillOne";
  if (path === copyGrow || path === copyShrink) return "typedRABCopy";
}

// The position of each conversion is explicit. The constructor and
// view used by the first invocation must survive the second one.
function copyPlan(grow,index) {
  if (grow) return [
    {slot:0,args:[null,2],after:[2,3,2,3,4,5]},
    {slot:1,args:[2,null],after:[0,1,0,1,4,5]},
  ];
  if (!index) return [
    {slot:0,args:[null,0,1],message:" evil target."},
    {slot:1,args:[0,null,3],message:" evil start."},
    {slot:2,args:[0,1,null],message:" evil end."},
  ];
  return [[
    {slot:0,args:[null,0],after:[0,1,0],message:" truncated copy forward."},
    {slot:1,args:[0,null],after:[2,1,2],message:" truncated copy backward."},
    {slot:0,args:[null,1],after:[0,1,1],message:" truncated overlapping copy forward."},
    {slot:1,args:[1,null],after:[0,2,2],message:" truncated overlapping copy backward."},
  ][index-1]];
}

function relay(object,path,enter,leave,run) {
  const descriptor = Object.getOwnPropertyDescriptor(object,"valueOf");
  assert.equal(typeof descriptor?.value,"function",path);
  const call = new Proxy(descriptor.value,{
    apply(fn,self,args) {
      assert.equal(self,object,path);
      assert.equal(args.length,0,path);
      enter();
      const result = Reflect.apply(fn,self,args);
      leave(result);
      return result;
    }
  });
  Object.defineProperty(object,"valueOf",{...descriptor,value:call});
  try { return run(); }
  finally { Object.defineProperty(object,"valueOf",descriptor); }
}

export function observeCopy(ctx,path,roster) {
  const grow = path === copyGrow;
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const blocks = new WeakSet();
  let index = 0, s;
  function finished() {
    if (s) {
      assert.equal(s.phase,"done",path);
      assert.equal(s.i,s.steps.length,path);
    }
  }
  function advance() {
    s.phase = ++s.i === s.steps.length ? "done" : "restore";
  }
  ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
    apply(fn,self,args) {
      finished();
      const row = Math.floor(index / roster.length);
      assert.ok(row < (grow ? 1 : 5),path);
      const C = roster[index++ % roster.length], width = C.BYTES_PER_ELEMENT;
      assert.deepEqual(Array.from(args),[4*width,8*width],path);
      const buffer = Reflect.apply(fn,self,args);
      assert.equal(buffer.byteLength,4*width,path);
      assert.equal(buffer.maxByteLength,8*width,path);
      assert.ok(!blocks.has(buffer) && buffer.resizable,path);
      blocks.add(buffer);
      const fixed = !grow && row === 0;
      s = {C,width,buffer,steps:copyPlan(grow,row),convert:C.name.includes("Big") ? BigInt : Number,
           size:grow ? 6 : fixed ? 2 : 3,phase:"ready",writes:0,i:0,fixed};
      return buffer;
    }
  });
  const resize = ctx.ArrayBuffer.prototype.resize;
  ctx.ArrayBuffer.prototype.resize = new Proxy(resize,{
    apply(fn,self,args) {
      const reset = s.phase === "restore";
      assert.equal(self,s.buffer,path);
      assert.equal(s.phase,reset ? "restore" : "coercing",path);
      const n = reset ? 4 : s.size;
      assert.deepEqual(Array.from(args),[n*s.width],path);
      const before = Array.from(new ctx.Uint8Array(s.buffer));
      const result = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,n*s.width,path);
      const kept = before.slice(0,n*s.width);
      assert.deepEqual(Array.from(new ctx.Uint8Array(self)),
        kept.concat(Array(n*s.width-kept.length).fill(0)),path);
      assert.equal(s.receiver.length,s.fixed && !reset ? 0 : n,path);
      s.phase = reset ? "ready" : "resized";
      if (reset) s.writes = 0;
      return result;
    }
  });
  ctx.MayNeedBigInt = new Proxy(ctx.MayNeedBigInt,{
    apply(fn,self,args) {
      const i = s.writes++;
      assert.ok(!s.fixed && i < (grow ? 6 : 4),path);
      assert.equal(s.phase,i < 4 ? "ready" : "resized",path);
      s.receiver ??= args[0];
      assert.equal(args[0],s.receiver,path);
      assert.equal(s.receiver.buffer,s.buffer,path);
      assert.equal(args.length,2,path);
      assert.equal(args[1],i,path);
      const x = Reflect.apply(fn,self,args);
      assert.equal(x,s.convert(i),path);
      return x;
    }
  });
  proto.copyWithin = new Proxy(proto.copyWithin,{
    apply(fn,self,args) {
      const step = s.steps[s.i];
      assert.equal(s.phase,s.fixed ? "inside" : "ready",path);
      assert.equal(s.writes,s.fixed ? 0 : 4,path);
      s.receiver ??= self;
      assert.equal(self,s.receiver,path);
      assert.equal(self.constructor,s.C,path);
      assert.equal(self.buffer,s.buffer,path);
      assert.equal(self.length,4,path);
      assert.equal(self.byteOffset,0,path);
      const input = s.fixed ? [0,0,0,0] : [0,1,2,3];
      assert.deepEqual(Array.from(self,Number),input,path);
      assert.deepEqual(Array.from(args,(x,i)=>i === step.slot ? null : x),step.args,path);
      const obj = args[step.slot];
      if (grow) {
        s.shared ??= obj;
        assert.equal(obj,s.shared,path);
      }
      s.phase = "entry";
      const enter = () => {
        assert.equal(s.phase,"entry",path);
        s.phase = "coercing";
      };
      const leave = result => {
        assert.equal(s.phase,"resized",path);
        assert.equal(result,grow ? 0 : 2,path);
        assert.equal(s.writes,grow ? 6 : s.fixed ? 0 : 4,path);
        if (!s.fixed) assert.deepEqual(Array.from(self,Number),
          grow ? [0,1,2,3,4,5] : [0,1,2],path);
        s.phase = "converted";
      };
      let out;
      try {
        out = relay(obj,path,enter,leave,()=>Reflect.apply(fn,self,args));
      } catch (error) {
        if (!s.fixed) throw error;
        assert.equal(s.phase,"converted",path);
        assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
        assert.equal(self.length,0,path);
        s.phase = "caught";
        throw error;
      }
      assert.ok(!s.fixed,path);
      assert.equal(s.phase,"converted",path);
      assert.equal(out,self,path);
      assert.deepEqual(Array.from(out,Number),step.after,path);
      s.phase = "result";
      return out;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.ok(s.fixed,path);
      assert.equal(s.phase,"ready",path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(args[2],s.C.name+s.steps[s.i].message,path);
      s.phase = "inside";
      const out = Reflect.apply(fn,self,args);
      assert.equal(s.phase,"caught",path);
      advance();
      return out;
    }
  });
  ctx.ToNumbers = new Proxy(ctx.ToNumbers,{
    apply(fn,self,args) {
      assert.equal(s.phase,"result",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],s.receiver,path);
      const result = Reflect.apply(fn,self,args);
      assert.deepEqual(Array.from(result),s.steps[s.i].after,path);
      s.numbers = result;
      s.phase = "compare";
      return result;
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      assert.equal(s.phase,"compare",path);
      assert.equal(args.length,grow ? 2 : 3,path);
      assert.equal(args[0],s.numbers,path);
      const step = s.steps[s.i];
      assert.deepEqual(Array.from(args[1]),step.after,path);
      if (!grow) assert.equal(args[2],s.C.name+step.message,path);
      const out = Reflect.apply(fn,self,args);
      advance();
      return out;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    finished();
    assert.equal(index,roster.length*(grow ? 1 : 5),path);
  };
}

// The local helper calls BigInt on its first argument in the BigInt
// families. A value hook can therefore invalidate the view before fill
// receives it. No other hook is allowed to run at that earlier point.
export function observeFill(ctx,path,roster) {
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const blocks = new WeakSet();
  let index = 0, s;
  ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
    apply(fn,self,args) {
      if (s) assert.equal(s.phase,"done",path);
      const slot = Math.floor(index / roster.length);
      assert.ok(slot < 3,path);
      const C = roster[index++ % roster.length], width = C.BYTES_PER_ELEMENT;
      assert.deepEqual(Array.from(args),[4*width,8*width],path);
      const buffer = Reflect.apply(fn,self,args);
      assert.equal(buffer.byteLength,4*width,path);
      assert.equal(buffer.maxByteLength,8*width,path);
      assert.ok(!blocks.has(buffer) && buffer.resizable,path);
      blocks.add(buffer);
      const big = C.name.includes("Big");
      s = {C,width,buffer,slot,big,early:big && slot===0,phase:"ready"};
      return buffer;
    }
  });
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      assert.equal(self,s.buffer,path);
      assert.equal(s.phase,"coercing",path);
      assert.deepEqual(Array.from(args),[2*s.width],path);
      assert.equal(self.byteLength,4*s.width,path);
      if (!s.early) assert.equal(s.receiver.length,4,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,2*s.width,path);
      if (!s.early) assert.equal(s.receiver.length,0,path);
      assert.deepEqual(Array.from(new ctx.Uint8Array(self)),Array(2*s.width).fill(0),path);
      s.phase = "resized";
      return result;
    }
  });
  const watched = (obj,run) => relay(obj,path,() => {
    assert.equal(s.phase,s.early ? "inside" : "fill",path);
    s.phase = "coercing";
  },value => {
    assert.equal(s.phase,"resized",path);
    assert.equal(value,[3,1,2][s.slot],path);
    s.phase = "converted";
  },run);
  ctx.BigInt = new Proxy(ctx.BigInt,{
    apply(fn,self,args) {
      assert.ok(s.big,path);
      assert.equal(s.phase,"inside",path);
      assert.equal(args.length,1,path);
      const call = () => Reflect.apply(fn,self,args);
      if (!s.early) assert.equal(args[0],3,path);
      const result = s.early ? watched(args[0],call) : call();
      assert.equal(s.phase,s.early ? "converted" : "inside",path);
      assert.equal(result,3n,path);
      s.phase = "wrapped";
      return result;
    }
  });
  proto.fill = new Proxy(proto.fill,{
    apply(fn,self,args) {
      assert.equal(s.phase,s.big ? "wrapped" : "inside",path);
      s.receiver = self;
      assert.equal(self.constructor,s.C,path);
      assert.equal(self.buffer,s.buffer,path);
      assert.equal(self.byteOffset,0,path);
      assert.equal(self.length,s.early ? 0 : 4,path);
      assert.equal(args.length,3,path);
      for (let i=0;i<args.length;i++) {
        if (i!==s.slot || s.early) assert.equal(args[i],[s.big ? 3n : 3,1,2][i],path);
      }
      s.phase = "fill";
      const call = () => Reflect.apply(fn,self,args);
      try {
        if (s.early) call();
        else watched(args[s.slot],call);
      } catch (error) {
        assert.equal(s.phase,s.early ? "fill" : "converted",path);
        assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
        assert.equal(self.length,0,path);
        assert.deepEqual(Array.from(new ctx.Uint8Array(s.buffer)),Array(2*s.width).fill(0),path);
        s.phase = "caught";
        throw error;
      }
      assert.fail(path);
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(s.phase,"ready",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.TypeError,path);
      s.phase = "inside";
      const result = Reflect.apply(fn,self,args);
      assert.equal(s.phase,"caught",path);
      s.phase = "done";
      return result;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(s.phase,"done",path);
    assert.equal(index,3*roster.length,path);
  };
}

// The initial lengths and both sides of each SameValue comparison
// are observed independently of fill's return value.
export function observeFillOne(ctx,path) {
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const expects = [1,0,4,123,0,0,0];
  let checks=0,phase="before",view;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(phase,checks<2 ? "before" : "after",path);
      assert.ok(checks<expects.length,path);
      const x = expects[checks++];
      assert.deepEqual(Array.from(args),[x,x],path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      assert.equal(phase,"coercing",path);
      assert.equal(self,view.buffer,path);
      assert.equal(self.byteLength,1,path);
      assert.deepEqual(Array.from(args),[4],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,4,path);
      assert.equal(view.length,4,path);
      assert.deepEqual(Array.from(view),[0,0,0,0],path);
      phase = "resized";
      return result;
    }
  });
  proto.fill = new Proxy(proto.fill,{
    apply(fn,self,args) {
      assert.equal(phase,"before",path);
      assert.equal(checks,2,path);
      assert.equal(args.length,1,path);
      assert.equal(self.constructor,ctx.Int8Array,path);
      assert.equal(self.byteOffset,0,path);
      assert.equal(self.buffer.maxByteLength,4,path);
      assert.deepEqual(Array.from(self),[0],path);
      view = self;
      const result = relay(args[0],path,() => {
        assert.equal(phase,"before",path);
        phase = "coercing";
      },value => {
        assert.equal(phase,"resized",path);
        assert.equal(value,123,path);
        phase = "converted";
      },() => Reflect.apply(fn,self,args));
      assert.equal(phase,"converted",path);
      assert.equal(result,self,path);
      assert.deepEqual(Array.from(result),[123,0,0,0],path);
      phase = "after";
      return result;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(phase,"after",path);
    assert.equal(checks,expects.length,path);
  };
}
