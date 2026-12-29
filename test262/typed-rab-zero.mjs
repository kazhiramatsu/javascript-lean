import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const file = "test/built-ins/TypedArray/prototype/slice/resize-count-bytes-to-zero.js";

export function typedRABZeroProfile(path) {
  if (path === file) return "typedRABZero";
}

export function typedRABZeroMetadata(row,profile) {
  assert.ok(profile && profile === typedRABZeroProfile(row.path),row.path);
  const includes = ["compareArray.js","testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["resizable-arraybuffer"],includes,
     ["assert.js","sta.js",...includes]],row.path);
}

export function typedRABZeroPlan(row,source,harness,profile) {
  typedRABZeroMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path);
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

// In a separate realm from the unmodified Script. The harness's list is
// iterated directly. No constructor wrapper or mutable factory filtering.
function observe(ctx,path) {
  const constructors = [ctx.Float64Array,ctx.Float32Array,
    ...(typeof ctx.Float16Array === "undefined" ? [] : [ctx.Float16Array]),
    ctx.Int32Array,ctx.Int16Array,ctx.Int8Array,ctx.Uint32Array,ctx.Uint16Array,ctx.Uint8Array,
    ctx.Uint8ClampedArray];
  assert.deepEqual(Array.from(ctx.typedArrayConstructors),constructors,path);
  assert.equal(ctx.TypedArray,Object.getPrototypeOf(ctx.Int8Array),path);
  const schedule = [
    ...constructors.map(S => ({S,T:S,custom:false})),
    ...constructors.flatMap(S => constructors.map(T => ({S,T,custom:true}))),
  ];
  const N = 4, blocks = new WeakSet();
  const proto = ctx.TypedArray.prototype;
  let pair = 0, i = 0, phase = "start", source, buffer, sliced;
  function step(was,next) { assert.equal(phase,was,path); phase = next; }
  function enter(custom) {
    const {S,T,custom:mode} = schedule[pair];
    assert.equal(custom,mode,path);
    step("start",custom ? "define" : "reset");
    assert.equal(i,0,path);
    if (custom) {
      assert.equal(ctx.SourceTA,S,path);
      assert.equal(ctx.TargetTA,T,path);
    } else assert.equal(ctx.TA,S,path);
    source = ctx.ta;
    buffer = ctx.buffer;
    assert.equal(Object.getPrototypeOf(source),S.prototype,path);
    assert.equal(Object.hasOwn(source,"constructor"),false,path);
    assert.equal(Object.getPrototypeOf(buffer),ctx.ArrayBuffer.prototype,path);
    assert.equal(buffer.resizable,true,path);
    assert.equal(buffer.maxByteLength,N*S.BYTES_PER_ELEMENT,path);
    assert.equal(buffer.byteLength,buffer.maxByteLength,path);
    assert.equal(source.buffer,buffer,path);
    assert.equal(source.byteOffset,0,path);
    assert.equal(source.length,N,path);
    assert.equal(blocks.has(buffer),false,path);
    blocks.add(buffer);
  }
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      enter(true);
      const {T} = schedule[pair];
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],source,path);
      assert.equal(args[1],"constructor",path);
      assert.deepEqual(Reflect.ownKeys(args[2]),["value"],path);
      assert.equal(args[2].value,T,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,source,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(source,"constructor"),
        {value:T,writable:false,configurable:false,enumerable:false},path);
      step("define","reset");
      return result;
    }
  });
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      if (phase === "start") enter(false);
      const shrinking = phase === "convert";
      step(shrinking ? "convert" : "reset","resize");
      const size = N * schedule[pair].S.BYTES_PER_ELEMENT;
      assert.equal(self,buffer,path);
      assert.equal(ctx.startIndex,i,path);
      assert.equal(self.byteLength,shrinking || i === 0 ? size : 0,path);
      assert.deepEqual(Array.from(args),[shrinking ? 0 : size],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.equal(self.byteLength,args[0],path);
      assert.equal(source.length,shrinking ? 0 : N,path);
      assert.deepEqual(Array.from(source),shrinking ? [] : [0,0,0,0],path);
      step("resize",shrinking ? "converted" : "fill");
      return result;
    }
  });
  proto.fill = new Proxy(proto.fill,{
    apply(fn,self,args) {
      step("fill","writing");
      assert.equal(self,source,path);
      assert.deepEqual(Array.from(args),[1],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,self,path);
      assert.deepEqual(Array.from(self),[1,1,1,1],path);
      step("writing","slice");
      return result;
    }
  });
  const species = Object.getOwnPropertyDescriptor(ctx.TypedArray,ctx.Symbol.species);
  Object.defineProperty(ctx.TypedArray,ctx.Symbol.species,{...species,
    get:new Proxy(species.get,{
      apply(fn,self,args) {
        step("species","getter");
        assert.equal(self,schedule[pair].T,path);
        assert.equal(args.length,0,path);
        assert.equal(source.length,0,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,self,path);
        step("getter","deliver");
        return result;
      }
    })
  });
  function fresh(view) {
    const {T} = schedule[pair];
    assert.equal(Object.getPrototypeOf(view),T.prototype,path);
    assert.equal(view.length,N-i,path);
    assert.equal(view.byteOffset,0,path);
    assert.equal(view.buffer.resizable,false,path);
    assert.equal(view.buffer.byteLength,(N-i)*T.BYTES_PER_ELEMENT,path);
    assert.equal(blocks.has(view.buffer),false,path);
    blocks.add(view.buffer);
    assert.deepEqual(Array.from(view),Array(N-i).fill(0),path);
  }
  proto.slice = new Proxy(proto.slice,{
    apply(fn,self,args) {
      step("slice","startValue");
      assert.equal(self,source,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],ctx.start,path);
      assert.deepEqual(Reflect.ownKeys(args[0]),["valueOf"],path);
      sliced = relay(args[0],path,() => step("startValue","convert"),value => {
        assert.equal(value,i,path);
        step("converted","species");
      },() => Reflect.apply(fn,self,args));
      fresh(sliced);
      step("deliver",schedule[pair].custom ? "instance" : "compare");
      return sliced;
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      step("compare","checking");
      const {S,T,custom} = schedule[pair];
      assert.equal(args.length,3,path);
      assert.equal(args[0],sliced,path);
      fresh(args[1]);
      const name = custom ? S.name + " to " + T.name : S.name;
      assert.equal(args[2],name + " with startIndex = " + i,path);
      const result = Reflect.apply(fn,self,args);
      if (++i === N+1) {
        i = 0;
        ++pair;
      }
      step("checking",i ? "reset" : "start");
      return result;
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      step("instance","compare");
      const {T} = schedule[pair];
      assert.equal(sliced instanceof T,true,path);
      assert.deepEqual(Array.from(args),[true,"is an instance of " + T.name],path);
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([phase,pair,i],["start",schedule.length,0],path);
  };
}
