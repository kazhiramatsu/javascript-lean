import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

const directory = "test/built-ins/TypedArray/prototype/join/";
const borrowed = "test/built-ins/Array/prototype/join/";
const sizes = new Map([
  [directory+"coerced-separator-grow.js",6],
  [directory+"coerced-separator-shrink.js",2],
  [borrowed+"coerced-separator-grow.js",6],
  [borrowed+"coerced-separator-shrink.js",2],
  [directory+"separator-tostring-once-after-resized.js",0],
]);
const basic = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

export function joinResizeProfile(path) {
  if (sizes.has(path) && path.startsWith(borrowed)) return "arrayJoinGrowth";
  if (sizes.has(path)) return sizes.get(path) ? "typedJoinGrowth" : "typedJoinOnce";
}

export function joinResizeMetadata(row,profile) {
  const {path} = row, once = profile === "typedJoinOnce";
  assert.ok(profile && profile === joinResizeProfile(path),path);
  const includes = once ? [] : ["resizableArrayBufferUtils.js"];
  const features = [...(once ? ["TypedArray"] : []),"resizable-arraybuffer"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
}

export function joinResizePlan(row,source,harness,profile) {
  const {path} = row;
  joinResizeMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  if (profile !== "typedJoinOnce") verifyResizeHelpers(row,harness,false);
  else for (const [name,digest] of basic) assert.equal(sha256(harness.get(name)),digest,name);
  return ctx => observe(ctx,path,sizes.get(path));
}

// Second realm only. The original executions receive no interceptors.
// The VM must allow the pinned helper's subclass constructor factory.
function observe(ctx,path,target) {
  const once = target === 0;
  const ordinary = path.startsWith(borrowed);
  const roster = once ? [ctx.Int8Array] : constructors(ctx,path);
  const plan = (once ? [false] : [true,false]).flatMap(fixed => roster.map(C => ({C,fixed})));
  const [start,maximum,token] = once ? [3,5,"-"] : [4,8,"."];
  const typed = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const lengthGetter = Object.getOwnPropertyDescriptor(typed,"length").get;
  const proto = ctx.ArrayBuffer.prototype;
  const seen = new Set();
  let index = 0, buffer, view, expected;
  let phase = once ? "zero" : "allocate";
  const step = (from,to) => {
    assert.equal(phase,from,path);
    phase = to;
  };
  const width = () => plan[index].C.BYTES_PER_ELEMENT;
  function allocated(b) {
    assert.ok(!seen.has(b),path);
    seen.add(b);
    buffer = b;
    assert.equal(Object.getPrototypeOf(b),proto,path);
    assert.equal(b.resizable,true,path);
    assert.equal(b.maxByteLength,maximum*width(),path);
    assert.equal(b.byteLength,start*width(),path);
  }
  function witness(length) {
    const {C} = plan[index];
    assert.equal(Object.getPrototypeOf(view),C.prototype,path);
    assert.equal(view.buffer,buffer,path);
    assert.deepEqual([view.byteOffset,Reflect.apply(lengthGetter,view,[]),view.byteLength],[0,length,length*width()],path);
    const zero = C.name.includes("Big") ? 0n : 0;
    for (let i=0; i<Math.max(start,length); i++) assert.equal(view[i],i<length ? zero : undefined,path);
  }
  if (!once) {
    ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
      apply(fn,self,args) {
        step("allocate","join");
        assert.deepEqual([...args],[start*width(),maximum*width()],path);
        const b = Reflect.apply(fn,self,args);
        allocated(b);
        return b;
      }
    });
  }
  proto.resize = new Proxy(proto.resize,{
    apply(fn,self,args) {
      step("resize","resizing");
      assert.equal(self,buffer,path);
      assert.deepEqual([...args],[target*width()],path);
      witness(start);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      assert.equal(self.byteLength,target*width(),path);
      const live = plan[index].fixed ? (target < start ? 0 : start) : target;
      witness(live);
      expected = Array.from({length:start},(_,i) => i<live ? "0" : "").join(token);
      step("resizing","return");
      return out;
    }
  });
  // The generic method performs Get(length) before invoking the separator.
  // Exempt observation code from its own probe by using the saved accessor.
  if (ordinary) {
    Object.defineProperty(typed,"length",{
      get: new Proxy(lengthGetter,{
        apply(fn,self,args) {
          step("length","convert");
          assert.equal(self,view,path);
          assert.equal(args.length,0,path);
          const value = Reflect.apply(fn,self,args);
          assert.equal(value,start,path);
          return value;
        }
      })
    });
  }
  const holder = ordinary ? ctx.Array.prototype : typed;
  holder.join = new Proxy(holder.join,{
    apply(fn,self,args) {
      step("join",ordinary ? "length" : "convert");
      assert.equal(args.length,1,path);
      view = self;
      if (once) allocated(self.buffer);
      witness(start);
      const object = args[0];
      assert.ok(Object.hasOwn(object,"toString"),path);
      object.toString = new Proxy(object.toString,{
        apply(method,receiver,values) {
          step("convert","resize");
          assert.equal(receiver,object,path);
          assert.equal(values.length,0,path);
          const value = Reflect.apply(method,receiver,values);
          step("return","converted");
          assert.equal(value,token,path);
          return value;
        }
      });
      const answer = Reflect.apply(fn,self,args);
      step("converted",once ? "one" : "check");
      assert.equal(answer,expected,path);
      return answer;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      if (phase === "zero") {
        assert.deepEqual([...args],[0,0],path);
        step("zero","join");
      } else if (phase === "one") {
        assert.deepEqual([...args],[1,1],path);
        step("one","check");
      } else {
        assert.deepEqual([...args],[expected,expected],path);
        index++;
        step("check",index === plan.length ? "done" : "allocate");
      }
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([index,seen.size,phase],[plan.length,plan.length,"done"],path);
  };
}
