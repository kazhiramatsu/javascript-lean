import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";

const root = "test/built-ins/TypedArray/prototype/values/";
const grow = root + "make-in-bounds-after-exhausted.js";
const shrink = root + "make-out-of-bounds-after-exhausted.js";

export function typedRABExhaustedProfile(path) {
  if (path === grow || path === shrink) return "typedRABExhausted";
}

export function typedRABExhaustedMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABExhaustedProfile(path),path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["TypedArray","resizable-arraybuffer"],[],
      ["assert.js","sta.js"]],path);
}

function schedule(path) {
  const shape = (n,k) => [["length",n],["assert",n],["byteOffset",k],["assert",k]];
  const result = value =>
    [["next",value],["assert",value === undefined],["assert",value]];
  const cut = [["resize",0],...shape(0,0)];
  if (path === grow) return [
    ...shape(3,0),["values"],...result(11),...cut,["resize",0],
    ...result(),["resize",5],...shape(5,0),...result(),
  ];
  return [...shape(2,1),["values"],...result(11),...result(22),...result(),...cut,...result()];
}

function observe(ctx,path) {
  const expected = schedule(path);
  const C = ctx.Int8Array;
  const typed = Object.getPrototypeOf(C.prototype);
  const proto = Object.getPrototypeOf(new C(0).values());
  const original = name => Object.getOwnPropertyDescriptor(typed,name).get;
  const bufferOf = original("buffer");
  const results = new Set();
  let cursor = 0, view, buffer, iterator;
  function event(key) {
    assert.ok(cursor < expected.length,path);
    const [kind,value] = expected[cursor++];
    assert.equal(key,kind,path);
    return value;
  }
  for (const key of ["length","byteOffset"]) {
    const descriptor = Object.getOwnPropertyDescriptor(typed,key);
    Object.defineProperty(typed,key,{...descriptor,get() {
      const expected = event(key);
      if (!view) {
        view = this;
        assert.equal(Object.getPrototypeOf(view),C.prototype,path);
        buffer = Reflect.apply(bufferOf,view,[]);
        assert.equal(buffer.byteLength,3,path);
        assert.equal(buffer.maxByteLength,5,path);
        assert.equal(buffer.resizable,true,path);
      }
      assert.equal(this,view,path);
      assert.equal(Reflect.apply(bufferOf,this,[]),buffer,path);
      const answer = Reflect.apply(descriptor.get,this,[]);
      assert.equal(answer,expected,path);
      return answer;
    }});
  }
  const ab = ctx.ArrayBuffer.prototype;
  ab.resize = new Proxy(ab.resize,{
    apply(fn,self,args) {
      const n = event("resize");
      assert.equal(self,buffer,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],n,path);
      const answer = Reflect.apply(fn,self,args);
      assert.equal(answer,undefined,path);
      assert.equal(buffer.byteLength,n,path);
      if (n > 0) for (let i=0;i<n;i++) assert.equal(view[i],0,path);
      return answer;
    },
  });
  typed.values = new Proxy(typed.values,{
    apply(fn,self,args) {
      event("values");
      assert.equal(self,view,path);
      assert.equal(args.length,0,path);
      assert.equal(view[0],11,path);
      assert.equal(view[1],22,path);
      assert.equal(view[2],path === grow ? 33 : undefined,path);
      iterator = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(iterator),proto,path);
      return iterator;
    },
  });
  proto.next = new Proxy(proto.next,{
    apply(fn,self,args) {
      if (!iterator || self !== iterator) return Reflect.apply(fn,self,args);
      const expected = event("next");
      assert.equal(args.length,0,path);
      const result = Reflect.apply(fn,self,args);
      assert.ok(!results.has(result),path);
      results.add(result);
      assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(result),["value","done"],path);
      for (const name of ["value","done"]) {
        const value = name === "value" ? expected : expected === undefined;
        assert.deepEqual(Object.getOwnPropertyDescriptor(result,name),
          {value,writable:true,enumerable:true,configurable:true},path);
      }
      return result;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const expected = event("assert");
      assert.equal(args.length,2,path);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      return Reflect.apply(fn,self,args);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(cursor,expected.length,path);
    assert.equal(results.size,path === grow ? 3 : 4,path);
  };
}

export function typedRABExhaustedPlan(row,source,harness,profile) {
  const {path} = row;
  typedRABExhaustedMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  assert.equal(sha256(harness.get("assert.js")),
    "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48",path);
  assert.equal(sha256(harness.get("sta.js")),
    "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35",path);
  return ctx => observe(ctx,path);
}
