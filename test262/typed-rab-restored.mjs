import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

const root = "test/built-ins/TypedArray/out-of-bounds-";
const getSet = root + "get-and-set.js";
const legacy = root + "behaves-like-detached.js";
const has = root + "has.js";

export function typedRABRestoredProfile(path) {
  if (path === legacy) return "typedRABPrototype";
  if (path === getSet || path === has) return "typedRABRestored";
}

export function typedRABRestoredMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABRestoredProfile(path),path);
  const includes = ["resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
}

function schedule(path,roster) {
  const events = [];
  for (const C of roster) {
    const cast = n => /Big/.test(C.name) ? BigInt(n) : n;
    const stage = (op,...args) => events.push({C,op,args});
    const same = (x,...more) => stage("sameValue",x,x,...more);
    const check = () => { for (let i=0;i<4;i++) stage("assert",true); };
    const resize = n => stage("resize",n * C.BYTES_PER_ELEMENT);
    const cell = n => stage("MayNeedBigInt",n,cast(n));
    stage("create",4 * C.BYTES_PER_ELEMENT,40 * C.BYTES_PER_ELEMENT);
    if (path === has) {
      check();
      for (const n of [2,4,40]) {
        resize(n);
        check();
      }
    } else {
      for (let i=0;i<4;i++) {
        stage("Convert",cast(0),0);
        same(0);
      }
      for (let i=0;i<4;i++) cell(i);
      for (let i=0;i<4;i++) {
        stage("Convert",cast(i),i);
        same(i,`${String(C)} array fails within-bounds read`);
      }
      resize(2);
      for (let i=0;i<4;i++) same(undefined);
      for (let i=0;i<4;i++) cell(10);
      for (const n of [4,40]) {
        resize(n);
        for (const i of [0,1,0,0]) {
          cell(i);
          same(cast(i));
        }
      }
    }
  }
  return events;
}

function loops(ctx,path,roster) {
  const events = schedule(path,roster);
  const seen = new Set();
  let cursor = 0, buffer, view, current, helper = false, checked = false;
  function next(op) {
    assert.ok(cursor < events.length,path);
    const event = events[cursor++];
    assert.equal(op,event.op,path);
    if (op !== "create") assert.equal(current,event.C,path);
    return event.args;
  }
  function cells(n,retained) {
    const C = current;
    assert.equal(buffer.byteLength,n*C.BYTES_PER_ELEMENT,path);
    const expected = Array.from({length:n},(_,i) => {
      const value = path === has || i >= retained ? 0 : i;
      return /Big/.test(C.name) ? BigInt(value) : value;
    });
    assert.deepEqual(Array.from(new C(buffer)),expected,path);
    if (view) {
      assert.equal(view.buffer,buffer,path);
      assert.equal(view.length,n < 4 ? 0 : 4,path);
      for (let i=0;i<4;i++) {
        assert.equal(i in view,n >= 4,path);
        assert.equal(view[i],n < 4 ? undefined : expected[i],path);
      }
    }
  }
  ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
    apply(fn,self,args) {
      if (buffer) cells(40,2);
      current = events[cursor]?.C;
      assert.deepEqual(Array.from(args),next("create"),path);
      buffer = Reflect.apply(fn,self,args);
      assert.ok(!seen.has(buffer),path);
      seen.add(buffer);
      view = undefined;
      assert.equal(buffer.maxByteLength,args[1],path);
      assert.equal(buffer.resizable,true,path);
      cells(4,0);
      return buffer;
    },
  });
  const ab = ctx.ArrayBuffer.prototype;
  ab.resize = new Proxy(ab.resize,{
    apply(fn,self,args) {
      assert.deepEqual(Array.from(args),next("resize"),path);
      assert.equal(self,buffer,path);
      const n = args[0]/current.BYTES_PER_ELEMENT;
      cells(n === 4 ? 2 : 4,n === 2 ? 4 : 2);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      cells(n,2);
      return result;
    },
  });
  ctx.Convert = new Proxy(ctx.Convert,{
    apply(fn,self,args) {
      const [before,after] = next("Convert");
      assert.deepEqual(Array.from(args),[before],path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(value,after,path);
      return value;
    },
  });
  ctx.MayNeedBigInt = new Proxy(ctx.MayNeedBigInt,{
    apply(fn,self,args) {
      const [argument,want] = next("MayNeedBigInt");
      assert.equal(args.length,2,path);
      view ??= args[0];
      assert.equal(args[0],view,path);
      assert.equal(Object.getPrototypeOf(view),current.prototype,path);
      assert.equal(view.buffer,buffer,path);
      assert.equal(args[1],argument,path);
      assert.equal(helper,false,path);
      helper = true;
      checked = false;
      let result;
      try {
        result = Reflect.apply(fn,self,args);
      } finally {
        helper = false;
      }
      assert.equal(checked,true,path);
      assert.equal(result,want,path);
      return result;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      if (helper) {
        assert.equal(checked,false,path);
        assert.deepEqual(Array.from(args),["number","number"],path);
        checked = true;
      } else assert.deepEqual(Array.from(args),next("sameValue"),path);
      return Reflect.apply(fn,self,args);
    },
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      assert.deepEqual(Array.from(args),next("assert"),path);
      return Reflect.apply(fn,self,args);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(cursor,events.length,path);
    assert.equal(seen.size,roster.length,path);
    cells(40,2);
  };
}

// The assigned prototype does not inherit typed-array accessors.
// Retain the corresponding intrinsic getters before the write.
function prototype(ctx,path) {
  const shared = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const getter = key => Object.getOwnPropertyDescriptor(shared,key).get;
  const byteLength = getter("byteLength");
  const store = getter("buffer");
  const root = ctx.Object.prototype;
  const descriptor = Object.getOwnPropertyDescriptor(root,"__proto__");
  assert.equal(typeof descriptor?.set,"function",path);
  let buffer, view, parent;
  let cursor = 0;
  const events = ["create","set","sameValue","assert","resize","sameValue","assert"];
  function event(op) {
    assert.equal(op,events[cursor++],path);
  }
  function observe(live) {
    assert.equal(Reflect.apply(store,view,[]),buffer,path);
    assert.equal(buffer.byteLength,live ? 16 : 0,path);
    assert.equal(Reflect.apply(byteLength,view,[]),live ? 4 : 0,path);
    assert.equal(Object.getPrototypeOf(view),parent,path);
    assert.equal(Object.getPrototypeOf(parent),root,path);
    assert.deepEqual(Reflect.ownKeys(parent),["2"],path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(parent,"2"),{
      value:"wrong value",writable:true,enumerable:true,configurable:true,
    },path);
    assert.equal(Reflect.get(parent,"2",view),"wrong value",path);
    assert.equal(view[2],live ? 10 : undefined,path);
    assert.equal(2 in view,live,path);
    assert.equal(Object.hasOwn(view,2),live,path);
    assert.equal(new ctx.Int8Array(buffer)[2],live ? 10 : undefined,path);
  }
  ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
    apply(fn,self,args) {
      event("create");
      assert.deepEqual(Array.from(args),[16,40],path);
      buffer = Reflect.apply(fn,self,args);
      assert.equal(buffer.resizable,true,path);
      assert.equal(buffer.byteLength,16,path);
      assert.equal(buffer.maxByteLength,40,path);
      return buffer;
    },
  });
  Object.defineProperty(root,"__proto__",{...descriptor,set:new Proxy(descriptor.set,{
    apply(fn,self,args) {
      event("set");
      assert.equal(args.length,1,path);
      view = self;
      parent = args[0];
      assert.equal(Object.getPrototypeOf(view),ctx.Int8Array.prototype,path);
      assert.equal(view.buffer,buffer,path);
      assert.equal(view.byteOffset,0,path);
      assert.equal(view.length,4,path);
      assert.equal(view[2],0,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.equal(Object.getPrototypeOf(view),parent,path);
      assert.equal(view[2],0,path);
      return result;
    },
  })});
  const ab = ctx.ArrayBuffer.prototype;
  ab.resize = new Proxy(ab.resize,{
    apply(fn,self,args) {
      event("resize");
      assert.equal(self,buffer,path);
      assert.deepEqual(Array.from(args),[0],path);
      observe(true);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      observe(false);
      return result;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      event("sameValue");
      const live = cursor === 3;
      observe(live);
      const expected = live ? 10 : undefined;
      assert.deepEqual(Array.from(args),[expected,expected],path);
      return Reflect.apply(fn,self,args);
    },
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      event("assert");
      observe(cursor === 4);
      assert.deepEqual(Array.from(args),[true],path);
      return Reflect.apply(fn,self,args);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(cursor,events.length,path);
    observe(false);
  };
}

export function typedRABRestoredPlan(row,source,harness,profile) {
  const {path} = row;
  typedRABRestoredMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  verifyResizeHelpers(row,harness,false);
  if (profile === "typedRABPrototype") return ctx => prototype(ctx,path);
  return ctx => loops(ctx,path,constructors(ctx,path));
}
