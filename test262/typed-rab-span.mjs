import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

const root = "test/built-ins/TypedArray/prototype/subarray/";
const grow = root + "coerced-begin-end-grow.js";
const shrink = root + "coerced-begin-end-shrink.js";
const offset = root + "result-byteOffset-from-out-of-bounds.js";

export function typedRABSpanProfile(path) {
  if (path === offset) return "typedRABOffset";
  if (path === grow || path === shrink) return "typedRABSpan";
}

export function typedRABSpanMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABSpanProfile(path),path);
  const features = path === offset ? ["TypedArray","resizable-arraybuffer"] : ["resizable-arraybuffer"];
  const includes = path === offset ? [] : ["compareArray.js","resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],features,includes,["assert.js","sta.js",...includes]],path);
}

// Observe the second realm only. Forward the same argument object, builtin,
// receiver, and inherited species. Keep the original constructor itself:
// auto-length calls cannot observe any extra, trailing undefined in these
// empty subclasses and intrinsic constructors.
function ordered(ctx,path,C,target,index,object,convert,invoke) {
  let step = 0;
  const hook = object.valueOf;
  const valueOf = new Proxy(hook,{apply(fn,self,args) {
    assert.equal(self,object,path);
    assert.equal(step++,0,path);
    assert.equal(args.length,0,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,index,path);
    convert();
    assert.equal(step++,1,path);
    return result;
  }});
  const read = (obj,key,n) => {
    assert.ok(!Object.hasOwn(obj,key),path);
    Object.defineProperty(obj,key,{configurable:true,get(){
      assert.equal(this,obj,path);
      assert.equal(step++,n,path);
      const value = Reflect.get(Object.getPrototypeOf(obj),key,obj);
      assert.equal(value,C,path);
      return value;
    }});
  };
  object.valueOf = valueOf;
  read(target,"constructor",2);
  read(C,ctx.Symbol.species,3);
  try {
    return invoke();
  } finally {
    delete target.constructor;
    delete C[ctx.Symbol.species];
    object.valueOf = hook;
    assert.equal(step,4,path);
  }
}

function observeOffset(ctx,path) {
  const C = ctx.Int8Array;
  const proto = Object.getPrototypeOf(C.prototype);
  const receivers = new Set(), outputs = new Set();
  const lengths = [6,0];
  let buffer, argument, calls = 0, index = 0, checks = 0;
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      buffer ??= self;
      assert.equal(buffer,self,path);
      assert.equal(self.maxByteLength,10,path);
      assert.ok(calls < 4,path);
      const n = calls++ % 2 ? 10 : 0;
      assert.equal(self.byteLength,10-n,path);
      assert.deepEqual(Array.from(args),[n],path);
      const r = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,n,path);
      return r;
    },
  });
  proto.subarray = new Proxy(proto.subarray,{
    apply(fn,self,args) {
      assert.ok(index < 2,path);
      assert.equal(calls,index*2+1,path);
      assert.equal(checks,index*2,path);
      assert.equal(self.buffer,buffer,path);
      assert.equal(self.byteOffset,0,path);
      assert.equal(self.length,0,path);
      assert.ok(!receivers.has(self) && !outputs.has(self),path);
      receivers.add(self);
      argument ??= args[0];
      assert.equal(args.length,1,path);
      assert.equal(args[0],argument,path);
      const result = ordered(ctx,path,C,self,1,argument,() => {
        assert.equal(calls,index*2+2,path);
        assert.equal(self.length,[6,2][index],path);
        assert.equal(self.byteOffset,4,path);
      },() => Reflect.apply(fn,self,args));
      assert.equal(result.buffer,buffer,path);
      assert.equal(Object.getPrototypeOf(result),C.prototype,path);
      assert.ok(!receivers.has(result) && !outputs.has(result),path);
      outputs.add(result);
      assert.equal(result.byteOffset,4,path);
      assert.equal(result.length,lengths[index++],path);
      return result;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(Math.floor(checks/2)+1,index,path);
      const k = [4,6,4,0][checks++];
      assert.deepEqual(Array.from(args),[k,k],path);
      return Reflect.apply(fn,self,args);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,index,checks],[4,2,4],path);
  };
}

function cases(path) {
  const begin = (value,last,tracking=false) => ({value,last,tracking});
  const end = (value,tracking=false) => ({value,tracking,end:true});
  if (path === grow) return [
    {...begin(0,1),before:2},{...end(1),before:2},
    begin(0),end(4),begin(0,"length",true),
  ];
  return [
    begin(0),begin(0,1),end(1),end(3),end(1),begin(0,1),end(1),
    begin(0,"length",true),begin(0,1,true),end(1,true),begin(0,-1,true),end(3,true),
  ];
}

function observeSpan(ctx,path,roster) {
  const plan = cases(path);
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const stores = new WeakSet(), objects = new WeakSet();
  let cursor = 0, current, expected;
  const data = s => Array.from(new s.C(s.buffer),Number);
  const length = Object.getOwnPropertyDescriptor(proto,"length");
  Object.defineProperty(proto,"length",{...length,get:new Proxy(length.get,{
    apply(fn,self,args) {
      const n = Reflect.apply(fn,self,args);
      if (current?.phase === "ready") {
        assert.equal(current.test.last,"length",path);
        assert.equal(current.evaluated,undefined,path);
        current.evaluated = self;
      }
      return n;
    },
  })});
  const finish = () => {
    if (current) assert.equal(current.phase,"done",path);
    assert.equal(expected,undefined,path);
  };
  ctx.CreateRabForTest = new Proxy(ctx.CreateRabForTest,{
    apply(fn,self,args) {
      finish();
      const C = roster[cursor % roster.length];
      const test = plan[Math.floor(cursor++ / roster.length)];
      assert.ok(test,path);
      assert.equal(args.length,1,path);
      assert.equal(C,args[0],path);
      const buffer = Reflect.apply(fn,self,args);
      const width = C.BYTES_PER_ELEMENT;
      assert.ok(!stores.has(buffer),path);
      stores.add(buffer);
      assert.equal(buffer.byteLength,4*width,path);
      assert.equal(buffer.maxByteLength,8*width,path);
      current = {C,test,buffer,width,phase:"seeding"};
      assert.deepEqual(data(current),[0,2,4,6],path);
      current.phase = test.before ? "prior" : "ready";
      return buffer;
    },
  });
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      const s = current;
      const early = s.phase === "prior";
      if (!early) assert.equal(s.phase,"coercing",path);
      const target = early ? s.test.before : path === shrink ? 2 : s.test.before ? 4 : 6;
      assert.equal(self,s.buffer,path);
      assert.deepEqual(Array.from(args),[target*s.width],path);
      const prior = data(s);
      const result = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,target*s.width,path);
      assert.deepEqual(data(s),Array.from({length:target},(_,i) => prior[i] ?? 0),path);
      s.phase = early ? "ready" : "resized";
      return result;
    },
  });
  proto.subarray = new Proxy(proto.subarray,{
    apply(fn,self,args) {
      const s = current;
      assert.equal(s.phase,"ready",path);
      s.phase = "checking";
      const {C,test,buffer} = s;
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(self.buffer,buffer,path);
      assert.equal(self.byteOffset,0,path);
      const original = test.before ? 0 : 4;
      assert.equal(self.length,original,path);
      assert.equal(s.evaluated,test.last === "length" ? self : undefined,path);
      const evil = args[test.end ? 1 : 0];
      assert.ok(!objects.has(evil),path);
      objects.add(evil);
      const end = test.end ? test.value : test.last === "length" ? original : test.last;
      const expectedArgs = test.end ? [0,evil] : end === undefined ? [evil] : [evil,end];
      assert.equal(args.length,expectedArgs.length,path);
      expectedArgs.forEach((arg,i) => assert.equal(args[i],arg,path));
      const first = test.end ? 0 : Math.min(original,test.value);
      const last = end === undefined ? original : end < 0 ? original + end : Math.min(original,end);
      const count = Math.max(last-first,0);
      const fail = path === shrink && first+count > 2;
      s.phase = "coercing";
      let result;
      try {
        result = ordered(ctx,path,C,self,test.value,evil,() => {
          assert.equal(s.phase,"resized",path);
          assert.equal(self.length,test.tracking ? data(s).length : path === shrink ? 0 : 4,path);
        },() => Reflect.apply(fn,self,args));
      } catch (e) {
        if (!fail) throw e;
        assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
        s.phase = "done";
        throw e;
      }
      assert.ok(!fail,path);
      assert.equal(Object.getPrototypeOf(result),C.prototype,path);
      assert.notEqual(self,result,path);
      assert.equal(result.buffer,buffer,path);
      assert.equal(result.length,count,path);
      assert.equal(result.byteOffset,first*s.width,path);
      const values = data(s).slice(first,first+count);
      assert.deepEqual(Array.from(result,Number),values,path);
      expected = {result,values};
      s.phase = "returned";
      return result;
    },
  });
  ctx.ToNumbers = new Proxy(ctx.ToNumbers,{
    apply(fn,self,args) {
      assert.equal(current.phase,"returned",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],expected.result,path);
      const values = Reflect.apply(fn,self,args);
      assert.deepEqual(Array.from(values),expected.values,path);
      expected = undefined;
      current.phase = "done";
      return values;
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    finish();
    assert.equal(cursor,roster.length*plan.length,path);
  };
}

export function typedRABSpanPlan(row,source,harness,profile) {
  const {path} = row;
  typedRABSpanMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  if (path !== offset) {
    verifyResizeHelpers(row,harness);
    return ctx => observeSpan(ctx,path,constructors(ctx,path));
  }
  assert.equal(sha256(harness.get("assert.js")),
    "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48",path);
  assert.equal(sha256(harness.get("sta.js")),
    "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35",path);
  return ctx => observeOffset(ctx,path);
}
