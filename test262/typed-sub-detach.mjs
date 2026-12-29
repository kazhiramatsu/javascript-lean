import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"],
]);

const file = "test/built-ins/TypedArray/prototype/subarray/byteoffset-with-detached-buffer.js";

export function typedSubDetachProfile(path) {
  if (path === file) return "typedSubDetach";
}

export function typedSubDetachMetadata(row,profile) {
  assert.ok(profile && profile === typedSubDetachProfile(row.path),row.path);
  const includes = ["testTypedArray.js","detachArrayBuffer.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Symbol.species","TypedArray"],includes,
     ["assert.js","sta.js",...includes]],row.path);
}

export function typedSubDetachPlan(row,source,harness,profile) {
  typedSubDetachMetadata(row,profile);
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

// The ordinary Script is executed in its own realm beforehand.
function observe(ctx,path) {
  const roster = factoryRoster(ctx,false,false,true).filter(({name}) => name.endsWith("ArrayBuffer"));
  const species = ctx.Symbol.species, blocks = new WeakSet();
  let main = 0, cursor = 0, total = 0, s;
  function step(before,after) {
    assert.equal(s.phase,before,path);
    s.phase = after;
  }
  function fresh(buffer) {
    assert.equal(blocks.has(buffer),false,path);
    blocks.add(buffer);
    assert.equal(Object.getPrototypeOf(buffer),ctx.ArrayBuffer.prototype,path);
    assert.equal(buffer.detached,false,path);
  }
  function data(obj,key) {
    const d = Object.getOwnPropertyDescriptor(obj,key);
    assert.deepEqual([d.writable,d.enumerable,d.configurable],[true,true,true],path);
    return d;
  }
  function saved() {
    assert.equal(s.buffer.detached,true,path);
    assert.equal(s.buffer.byteLength,0,path);
    assert.equal(s.sample.buffer,s.buffer,path);
    assert.equal(s.sample.byteOffset,0,path);
    assert.equal(s.sample.length,0,path);
  }
  ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
    apply(fn,self,args) {
      step("value","detach");
      assert.equal(args.length,1,path);
      assert.equal(args[0],s.buffer,path);
      assert.equal(s.sample.byteOffset,s.w,path);
      const result = Reflect.apply(fn,self,args);
      saved();
      ++total;
      step("detach","converted");
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const [before,after,value] = [
        ["inside","offset",s.buffer],
        ["offset","length",2*s.w],
        ["length","return",0],
        ["identity","done",s.result],
      ][s.calls++];
      step(before,after);
      assert.equal(args.length,2,path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.TypedArray.prototype.subarray = new Proxy(ctx.TypedArray.prototype.subarray,{
    apply(fn,self,args) {
      step("invoke","coerce");
      assert.equal(self,s.sample,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],1,path);
      assert.equal(self.byteOffset,s.w,path);
      assert.equal(self.length,1,path);
      const end = args[1];
      assert.deepEqual(Reflect.ownKeys(end),["valueOf"],path);
      const holder = data(self,"constructor").value;
      assert.equal(Object.getPrototypeOf(holder),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(holder),[species],path);
      const descriptor = data(holder,species);
      const wrapper = new Proxy(descriptor.value,{
        construct(C,params,target) {
          step("species","inside");
          assert.equal(target,wrapper,path);
          saved();
          assert.equal(params.length,3,path);
          assert.equal(params[0],s.buffer,path);
          assert.deepEqual(Array.from(params).slice(1),[2*s.w,0],path);
          const result = Reflect.construct(C,params,C);
          assert.equal(result,s.result,path);
          step("return","returned");
          return result;
        }
      });
      Object.defineProperty(holder,species,{...descriptor,value:wrapper});
      let out;
      try {
        out = relay(end,path,() => step("coerce","value"),value => {
          assert.equal(value,0,path);
          step("converted","species");
        },() => Reflect.apply(fn,self,args));
      } finally { Object.defineProperty(holder,species,descriptor); }
      step("returned","identity");
      assert.equal(out,s.result,path);
      assert.equal(out.length,0,path);
      assert.equal(out.buffer.detached,false,path);
      return out;
    }
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.equal(++main,1,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["arraybuffer"],path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      args[0] = new Proxy(args[0],{
        apply(body,that,params) {
          const {ctor,name} = roster[cursor++];
          assert.equal(params.length,2,path);
          assert.equal(params[0],ctor,path);
          assert.equal(params[1].name,name,path);
          const w = ctor.BYTES_PER_ELEMENT;
          s = {w,phase:"factory",calls:0};
          const factory = new Proxy(params[1],{
            apply(make,receiver,values) {
              step("factory","sample");
              assert.deepEqual(Array.from(values),[2*w],path);
              const buffer = Reflect.apply(make,receiver,values);
              fresh(buffer);
              // The helper takes an element count. Its byte size has
              // another width factor, independent of the source offset.
              assert.equal(buffer.byteLength,2*w*w,path);
              assert.equal(buffer.resizable,name !== "bound makeArrayBuffer",path);
              return s.buffer = buffer;
            }
          });
          const TA = new Proxy(ctor,{
            construct(C,values,target) {
              assert.equal(target,TA,path);
              const first = s.phase === "sample";
              step(first ? "sample" : "result",first ? "result" : "invoke");
              assert.deepEqual(Array.from(values),first ? [s.buffer,w,1] : [0],path);
              if (first) assert.equal(values[0],s.buffer,path);
              const view = Reflect.construct(C,values,C);
              assert.equal(Object.getPrototypeOf(view),C.prototype,path);
              if (first) {
                assert.equal(view.buffer,s.buffer,path);
                return s.sample = view;
              }
              fresh(view.buffer);
              assert.equal(view.length,0,path);
              return s.result = view;
            }
          });
          const result = Reflect.apply(body,that,[TA,factory]);
          assert.equal(result,undefined,path);
          assert.deepEqual([s.phase,s.calls],["done",4],path);
          s = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.ok(roster.length > 0,path);
    assert.deepEqual([main,cursor,total],[1,roster.length,roster.length],path);
    return total;
  };
}
