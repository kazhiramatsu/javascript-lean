import { constructionProfile, observeBound } from "./typed-rab-construction.mjs";
import { observeCopy, observeFill, observeFillOne, rangeProfile } from "./typed-rab-range.mjs";
import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

const root = "test/built-ins/TypedArray/prototype/subarray/";
const grow = root + "coerced-begin-end-grow.js";
const shrink = root + "coerced-begin-end-shrink.js";
const offset = root + "result-byteOffset-from-out-of-bounds.js";

const sliceRoot = "test/built-ins/TypedArray/prototype/slice/";
const sliceGrow = sliceRoot + "coerced-start-end-grow.js";
const sliceShrink = sliceRoot + "coerced-start-end-shrink.js";

const mapRoot = "test/built-ins/TypedArray/prototype/map/speciesctor-resizable-buffer-";
const mapGrow = mapRoot+"grow.js", mapShrink = mapRoot+"shrink.js";

export function typedRABSpanProfile(path) {
  if (constructionProfile(path)) return constructionProfile(path);
  if (rangeProfile(path)) return rangeProfile(path);
  if (path === mapGrow || path === mapShrink) return "typedRABMapSpecies";
  if (path === sliceRoot + "speciesctor-resize.js") return "typedRABSpecies";
  if (path === sliceGrow || path === sliceShrink) return "typedRABSlice";
  if (path === offset) return "typedRABOffset";
  if (path === grow || path === shrink) return "typedRABSpan";
}

export function typedRABSpanMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABSpanProfile(path),path);
  const helperFree = path === offset || profile === "typedRABFillOne";
  const features = helperFree ? ["TypedArray","resizable-arraybuffer"] : ["resizable-arraybuffer"];
  const includes = helperFree ? [] : ["typedRABFill","typedRABBound"].includes(profile) ?
    ["resizableArrayBufferUtils.js"] : ["compareArray.js","resizableArrayBufferUtils.js"];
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

function observeSlice(ctx,path,roster) {
  const grows = path === sliceGrow;
  const phases = grows ?
    [{starts:[null]}, {starts:[4,3]}] :
    [{starts:[null],fixed:true}, {starts:[null,null]},
     {starts:[1],fixed:true}, {starts:[1]}];
  const desired = grows ? 6 : 2;
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const seen = new WeakSet();
  const data = s => Array.from(new s.C(s.buffer),Number);
  let cursor = 0, active;
  const finish = () => {
    if (!active) return;
    assert.equal(active.state,"ready",path);
    assert.equal(active.call,active.row.starts.length,path);
    assert.equal(active.buffer.byteLength,desired*active.width,path);
    assert.deepEqual(data(active),active.cells,path);
  };
  ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
    apply(fn,self,args) {
      finish();
      const C = roster[cursor % roster.length];
      const row = phases[Math.floor(cursor++ / roster.length)];
      assert.ok(row,path);
      const width = C.BYTES_PER_ELEMENT;
      assert.deepEqual(Array.from(args),[4*width,8*width],path);
      const buffer = Reflect.apply(fn,self,args);
      assert.ok(!seen.has(buffer),path);
      seen.add(buffer);
      active = {C,row,buffer,width,call:0,state:"ready",cells:Array(4).fill(0)};
      assert.deepEqual(data(active),active.cells,path);
      if (!row.fixed) active.cells = [1,2,3,4];
      return buffer;
    },
  });
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      const s = active;
      assert.equal(s.state,"coercing",path);
      assert.equal(self,s.buffer,path);
      assert.deepEqual(Array.from(args),[desired*s.width],path);
      assert.deepEqual(data(s),s.cells,path);
      const result = Reflect.apply(fn,self,args);
      s.cells = Array.from({length:desired},(_,i) => s.cells[i] ?? 0);
      s.state = "resized";
      assert.deepEqual(data(s),s.cells,path);
      return result;
    },
  });
  proto.slice = new Proxy(proto.slice,{
    apply(fn,self,args) {
      const s = active;
      assert.equal(s.state,"ready",path);
      const first = s.row.starts[s.call++];
      assert.notEqual(first,undefined,path);
      const end = first !== null;
      if (!s.view) {
        s.view = self;
        s.object = args[end ? 1 : 0];
      }
      assert.equal(self,s.view,path);
      assert.equal(self.buffer,s.buffer,path);
      assert.equal(self.constructor,s.C,path);
      assert.equal(self.byteOffset,0,path);
      assert.equal(self.length,s.cells.length,path);
      assert.deepEqual(data(s),s.cells,path);
      assert.equal(args.length,end ? 2 : 1,path);
      if (end) assert.equal(args[0],first,path);
      assert.equal(args[end ? 1 : 0],s.object,path);
      const index = end ? 5 : 0;
      const from = first ?? 0;
      const last = end ? Math.min(index,s.cells.length) : s.cells.length;
      const count = Math.max(last-from,0);
      s.state = "coercing";
      let result;
      try {
        result = ordered(ctx,path,s.C,self,index,s.object,() => {
          assert.equal(s.state,"resized",path);
          assert.equal(self.length,s.row.fixed ? 0 : desired,path);
        },() => Reflect.apply(fn,self,args));
      } catch (e) {
        if (!s.row.fixed) throw e;
        assert.ok(count > 0,path);
        assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
        s.state = "ready";
        throw e;
      }
      assert.ok(!s.row.fixed,path);
      assert.equal(Object.getPrototypeOf(result),s.C.prototype,path);
      assert.ok(!seen.has(result.buffer),path);
      seen.add(result.buffer);
      assert.equal(result.buffer.resizable,false,path);
      assert.equal(result.byteOffset,0,path);
      assert.equal(result.length,count,path);
      assert.equal(result.buffer.byteLength,count*s.width,path);
      s.want = Array.from({length:count},(_,i) => s.cells[from+i] ?? 0);
      assert.deepEqual(Array.from(result,Number),s.want,path);
      const copied = Math.max(0,Math.min(last,desired)-from)*s.width;
      const bytes = new ctx.Uint8Array(result.buffer);
      assert.deepEqual(Array.from(bytes),[
        ...new ctx.Uint8Array(s.buffer,Math.min(from,desired)*s.width,copied),
        ...Array(count*s.width-copied).fill(0),
      ],path);
      s.output = result;
      s.state = "returned";
      return result;
    },
  });
  ctx.ToNumbers = new Proxy(ctx.ToNumbers,{
    apply(fn,self,args) {
      const s = active;
      assert.equal(s.state,"returned",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],s.output,path);
      const values = Reflect.apply(fn,self,args);
      assert.deepEqual(Array.from(values),s.want,path);
      s.state = "ready";
      return values;
    },
  });
  return result => {
    assert.equal(result,undefined,path);
    finish();
    assert.equal(cursor,roster.length*phases.length,path);
  };
}

// Observe one extra derived constructor over each permitted helper
// constructor. A proxy observes the outer Construct operation, then
// invokes the original class with itself as newTarget. Its super call,
// resize, and return run the original class body in the test realm.
function observeSpecies(ctx,path,roster) {
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const symbol = ctx.Symbol.species;
  const stores = new WeakSet();
  let index = 0, s;
  const finish = () => {
    if (s) assert.equal(s.phase,"done",path);
  };
  const bytes = buffer => Array.from(new ctx.Uint8Array(buffer));
  ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
    apply(fn,self,args) {
      finish();
      const kind = Math.floor(index / roster.length);
      const split = kind === 3;
      const C = split ? ctx.Uint16Array : roster[index % roster.length];
      index++;
      const width = C.BYTES_PER_ELEMENT;
      assert.deepEqual(Array.from(args),[4*width,8*width],path);
      const buffer = Reflect.apply(fn,self,args);
      assert.equal(buffer.byteLength,4*width,path);
      assert.equal(buffer.maxByteLength,8*width,path);
      assert.ok(!stores.has(buffer),path);
      stores.add(buffer);
      s = {kind,split,C,width,buffer,phase:"initial",writes:0,
           size:split ? 5 : 2*width,count:kind === 2 ? 2 : 4};
      return buffer;
    },
  });
  ctx.MayNeedBigInt = new Proxy(ctx.MayNeedBigInt,{
    apply(fn,self,args) {
      assert.equal(s.phase,"initial",path);
      assert.notEqual(s.kind,0,path);
      const [view,n] = args;
      s.writer ??= view;
      assert.equal(s.writer,view,path);
      assert.equal(view.constructor,s.split ? ctx.Uint8Array : s.C,path);
      assert.equal(view.buffer,s.buffer,path);
      assert.equal(args.length,2,path);
      assert.equal(n,s.split ? 255 : 1,path);
      s.writes++;
      const x = Reflect.apply(fn,self,args);
      assert.equal(x,s.C.name.includes("Big") ? BigInt(n) : n,path);
      return x;
    },
  });
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      assert.equal(s.phase,"construct",path);
      assert.equal(self,s.buffer,path);
      assert.deepEqual(Array.from(args),[s.size],path);
      assert.deepEqual(bytes(self),s.before,path);
      const result = Reflect.apply(fn,self,args);
      assert.deepEqual(bytes(self),s.before.slice(0,s.size),path);
      assert.equal(s.receiver.length,s.kind === 0 ? 0 : 2,path);
      s.phase = "resized";
      return result;
    },
  });
  proto.slice = new Proxy(proto.slice,{
    apply(fn,self,args) {
      assert.equal(s.phase,s.split ? "checked" : "initial",path);
      assert.equal(s.writes,s.split ? 8 : s.kind === 0 ? 0 : 4,path);
      assert.deepEqual(Array.from(args),s.kind === 2 ? [-3,-1] : [],path);
      const C = self.constructor;
      assert.equal(Object.getPrototypeOf(C),s.C,path);
      assert.equal(Object.getPrototypeOf(C.prototype),s.C.prototype,path);
      assert.equal(self.buffer,s.buffer,path);
      assert.equal(self.byteOffset,0,path);
      assert.equal(self.length,4,path);
      assert.notEqual(self,s.writer,path);
      if (s.split) assert.equal(self,s.prechecked,path);
      assert.deepEqual(Array.from(self,Number),Array(4).fill(s.split ? 65535 : s.kind === 0 ? 0 : 1),path);
      s.receiver = self;
      s.before = bytes(self.buffer);
      s.phase = "enter";
      const proxy = new Proxy(C,{
        construct(target,params,newTarget) {
          assert.equal(s.phase,"species",path);
          assert.equal(newTarget,proxy,path);
          assert.deepEqual(Array.from(params),[s.count],path);
          s.phase = "construct";
          const made = Reflect.construct(target,params,target);
          assert.equal(s.phase,"resized",path);
          assert.equal(Object.getPrototypeOf(made),C.prototype,path);
          assert.equal(made.length,s.count,path);
          assert.equal(made.byteOffset,0,path);
          assert.ok(!stores.has(made.buffer),path);
          stores.add(made.buffer);
          assert.equal(made.buffer.resizable,false,path);
          assert.deepEqual(bytes(made.buffer),Array(s.width*s.count).fill(0),path);
          s.output = made;
          s.phase = "constructed";
          return made;
        },
      });
      assert.ok(!Object.hasOwn(C,symbol),path);
      Object.defineProperty(C,symbol,{configurable:true,get() {
        assert.equal(this,C,path);
        assert.equal(s.phase,"enter",path);
        assert.equal(Reflect.get(s.C,symbol,C),C,path);
        s.phase = "species";
        return proxy;
      }});
      let value;
      try {
        value = Reflect.apply(fn,self,args);
      } catch (e) {
        if (s.kind !== 0) throw e;
        assert.equal(s.phase,"constructed",path);
        assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
        s.phase = "done";
        throw e;
      } finally {
        delete C[symbol];
      }
      assert.notEqual(s.kind,0,path);
      assert.equal(s.phase,"constructed",path);
      assert.equal(value,s.output,path);
      const start = s.kind === 2 ? 1 : 0;
      const prefix = s.before.slice(start*s.width,2*s.width);
      assert.deepEqual(bytes(value.buffer),
        [...prefix,...Array(s.width*s.count-prefix.length).fill(0)],path);
      s.values = Array.from(value,Number);
      s.phase = s.split ? "done" : "returned";
      return value;
    },
  });
  ctx.ToNumbers = new Proxy(ctx.ToNumbers,{
    apply(fn,self,args) {
      assert.equal(args.length,1,path);
      const out = Reflect.apply(fn,self,args);
      if (s.split) {
        assert.equal(s.phase,"initial",path);
        s.prechecked = args[0];
        assert.deepEqual(Array.from(out),Array(4).fill(65535),path);
        s.phase = "checked";
      } else {
        assert.equal(s.phase,"returned",path);
        assert.equal(args[0],s.output,path);
        assert.deepEqual(Array.from(out),s.values,path);
        s.phase = "done";
      }
      return out;
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    finish();
    assert.equal(index,roster.length*3+1,path);
  };
}

// Install the constructor relay only during map in the watched realm.
// Interpose on super as well. This observes allocation before resize,
// even when shrinking makes every source slot inaccessible.
function observeMapSpecies(ctx,path,roster) {
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const symbol = ctx.Symbol.species;
  const growth = path === mapGrow;
  const buffers = new WeakSet();
  const bytes = b => Array.from(new ctx.Uint8Array(b));
  let index = 0, s;
  ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
    apply(fn,self,args) {
      if (s) assert.equal(s.phase,"done",path);
      assert.ok(index < roster.length*2,path);
      const fixed = index < roster.length, base = roster[index++ % roster.length];
      const width = base.BYTES_PER_ELEMENT;
      const convert = base.name.includes("Big") ? BigInt : Number;
      const writes = fixed && !growth ? 0 : 4;
      const values = growth ? [0,1,2,3] : fixed ?
        Array(4).fill(undefined) : [0,1,undefined,undefined];
      assert.deepEqual(Array.from(args),[4*width,8*width],path);
      const buffer = Reflect.apply(fn,self,args);
      assert.equal(buffer.byteLength,4*width,path);
      assert.equal(buffer.maxByteLength,8*width,path);
      assert.ok(!buffers.has(buffer) && buffer.resizable,path);
      buffers.add(buffer);
      s = {base,buffer,width,fixed,convert,writes,values,phase:"ready",count:0,
        size:(growth ? 6 : 2)*width,k:0,pushes:0};
      return buffer;
    }
  });
  ctx.MayNeedBigInt = new Proxy(ctx.MayNeedBigInt,{
    apply(fn,self,args) {
      const i = s.count++;
      assert.equal(s.phase,"ready",path);
      assert.ok(i < s.writes,path);
      assert.equal(args.length,2,path);
      assert.equal(args[1],i,path);
      s.writer ??= args[0];
      assert.equal(s.writer,args[0],path);
      assert.equal(s.writer.constructor,s.base,path);
      assert.equal(s.writer.buffer,s.buffer,path);
      s.phase = "helper";
      const value = Reflect.apply(fn,self,args);
      assert.equal(s.phase,"number",path);
      assert.equal(value,s.convert(i),path);
      s.phase = "ready";
      return value;
    }
  });
  const resize = ctx.ArrayBuffer.prototype.resize;
  ctx.ArrayBuffer.prototype.resize = new Proxy(resize,{
    apply(fn,self,args) {
      assert.equal(s.phase,"allocated",path);
      assert.equal(self,s.buffer,path);
      assert.deepEqual(Array.from(args),[s.size],path);
      assert.deepEqual(bytes(self),s.previous,path);
      const result = Reflect.apply(fn,self,args);
      const kept = s.previous.slice(0,s.size);
      assert.deepEqual(bytes(self),kept.concat(Array(s.size-kept.length).fill(0)),path);
      assert.equal(s.receiver.length,s.fixed ? (growth ? 4 : 0) : (growth ? 6 : 2),path);
      assert.equal(s.output.length,4,path);
      s.phase = "resized";
      return result;
    }
  });
  ctx.Array.prototype.push = new Proxy(ctx.Array.prototype.push,{
    apply(fn,self,args) {
      if (s?.phase !== "callback") return Reflect.apply(fn,self,args);
      s.log ??= self;
      assert.equal(self,s.log,path);
      assert.equal(self.length,s.k,path);
      assert.deepEqual(Array.from(args),[s.values[s.k]],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,++s.pushes,path);
      s.phase = "pushed";
      return result;
    }
  });
  proto.map = new Proxy(proto.map,{
    apply(fn,self,args) {
      assert.equal(s.phase,"ready",path);
      assert.equal(args.length,1,path);
      assert.equal(s.count,s.writes,path);
      assert.equal(self.length,4,path);
      assert.equal(self.byteOffset,0,path);
      assert.equal(self.buffer,s.buffer,path);
      assert.notEqual(self,s.writer,path);
      const C = self.constructor;
      assert.equal(Object.getPrototypeOf(C),s.base,path);
      assert.equal(Object.getPrototypeOf(C.prototype),s.base.prototype,path);
      assert.deepEqual(Array.from(self,Number),s.writes ? [0,1,2,3] : [0,0,0,0],path);
      s.previous = bytes(self.buffer);
      s.receiver = self;
      s.phase = "entered";
      const sup = new Proxy(s.base,{
        construct(base,values,nt) {
          assert.equal(nt,C,path);
          assert.equal(s.phase,"allocating",path);
          assert.deepEqual(Array.from(values),[4],path);
          assert.equal(s.buffer.byteLength,4*s.width,path);
          const made = Reflect.construct(base,values,nt);
          assert.equal(Object.getPrototypeOf(made),C.prototype,path);
          assert.equal(made.length,4,path);
          assert.ok(!buffers.has(made.buffer),path);
          buffers.add(made.buffer);
          assert.equal(made.buffer.resizable,false,path);
          assert.deepEqual(bytes(made.buffer),Array(4*s.width).fill(0),path);
          s.output = made;
          s.phase = "allocated";
          return made;
        }
      });
      const species = new Proxy(C,{
        construct(cls,params,nt) {
          assert.equal(s.phase,"selected",path);
          assert.equal(nt,species,path);
          assert.deepEqual(Array.from(params),[4],path);
          s.phase = "allocating";
          Object.setPrototypeOf(C,sup);
          let made;
          try { made = Reflect.construct(cls,params,C); }
          finally { Object.setPrototypeOf(C,s.base); }
          assert.equal(s.phase,"resized",path);
          assert.equal(made,s.output,path);
          s.phase = "iterating";
          return made;
        }
      });
      assert.ok(!Object.hasOwn(C,symbol) && !Object.hasOwn(self,"constructor"),path);
      Object.defineProperty(self,"constructor",{configurable:true,get() {
        assert.equal(this,self,path);
        assert.equal(s.phase,"entered",path);
        s.phase = "getter";
        return C;
      }});
      Object.defineProperty(C,symbol,{configurable:true,get() {
        assert.equal(this,C,path);
        assert.equal(s.phase,"getter",path);
        assert.equal(Reflect.get(s.base,symbol,C),C,path);
        s.phase = "selected";
        return species;
      }});
      args[0] = new Proxy(args[0],{
        apply(cb,receiver,params) {
          assert.equal(s.phase,"iterating",path);
          assert.equal(receiver,undefined,path);
          assert.ok(s.k < 4,path);
          assert.equal(params.length,3,path);
          assert.equal(params[0],s.values[s.k] === undefined ? undefined : s.convert(s.k),path);
          assert.equal(params[1],s.k,path);
          assert.equal(params[2],self,path);
          s.phase = "callback";
          const v = Reflect.apply(cb,receiver,params);
          assert.equal(v,s.convert(0),path);
          assert.equal(s.phase,"pushed",path);
          s.k++;
          s.phase = "iterating";
          return v;
        }
      });
      let result;
      try { result = Reflect.apply(fn,self,args); }
      finally { delete C[symbol]; delete self.constructor; }
      assert.equal(s.phase,"iterating",path);
      assert.equal(result,s.output,path);
      assert.deepEqual([s.k,s.pushes],[4,4],path);
      assert.deepEqual(Array.from(result),Array(4).fill(s.convert(0)),path);
      s.phase = "returned";
      return result;
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      assert.equal(s.phase,"returned",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],s.log,path);
      for (const values of args) assert.deepEqual(Array.from(values),s.values,path);
      const result = Reflect.apply(fn,self,args);
      s.phase = "compared";
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      if (s.phase === "helper") {
        assert.deepEqual(Array.from(args),["number","number"],path);
        s.phase = "number";
      } else {
        assert.equal(s.phase,"compared",path);
        assert.deepEqual(Array.from(args),[s.size,s.size],path);
        s.phase = "done";
      }
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(s.phase,"done",path);
    assert.equal(index,2*roster.length,path);
  };
}

export function typedRABSpanPlan(row,source,harness,profile) {
  const {path} = row;
  typedRABSpanMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  if (path !== offset && profile !== "typedRABFillOne") {
    verifyResizeHelpers(row,harness,row.includes.includes("compareArray.js"));
    const observe = profile === "typedRABBound" ? observeBound :
      profile === "typedRABFill" ? observeFill :
      profile === "typedRABCopy" ? observeCopy :
      profile === "typedRABMapSpecies" ? observeMapSpecies :
      profile === "typedRABSpecies" ? observeSpecies :
      profile === "typedRABSlice" ? observeSlice : observeSpan;
    return ctx => observe(ctx,path,constructors(ctx,path));
  }
  assert.equal(sha256(harness.get("assert.js")),
    "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48",path);
  assert.equal(sha256(harness.get("sta.js")),
    "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35",path);
  return ctx => profile === "typedRABFillOne" ? observeFillOne(ctx,path) : observeOffset(ctx,path);
}
