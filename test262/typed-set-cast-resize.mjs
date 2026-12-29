import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const file = "test/built-ins/TypedArray/prototype/set/array-arg-value-conversion-resizes-array-buffer.js";

export function typedSetCastResizeProfile(path) {
  if (path === file) return "typedSetCastResize";
}

export function typedSetCastResizeMetadata(row,profile) {
  assert.ok(profile === "typedSetCastResize" && row.path === file,row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],["compareArray.js"],
      ["assert.js","sta.js","compareArray.js"]],row.path);
}

export function typedSetCastResizePlan(row,source,harness,profile) {
  typedSetCastResizeMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path);
}

function observe(ctx,path) {
  const events = ["shrink","shrink","shrink","grow","grow"];
  const counters = {grow:0,shrink:0};
  let phase = "set", index = 0, cells = [0,0,0,0,0];
  const check = () => {
    assert.equal(ctx.rab.byteLength,cells.length,path);
    assert.equal(ctx.typedArray.length,cells.length,path);
    assert.equal(ctx.typedArray.buffer,ctx.rab,path);
    assert.deepEqual(Array.from(ctx.typedArray),cells,path);
    assert.equal(ctx.growNumber,counters.grow,path);
    assert.equal(ctx.shrinkNumber,counters.shrink,path);
  };
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      assert.equal(phase,"resize",path);
      assert.equal(self,ctx.rab,path);
      check();
      const n = cells.length + (events[index] === "grow" ? 1 : -1);
      assert.deepEqual(Array.from(args),[n],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      if (n > cells.length) cells.push(0);
      else cells.pop();
      check();
      phase = "step";
      return result;
    }
  });
  function watch(object,key,descriptor,undo) {
    const saved = Object.getOwnPropertyDescriptor(object,key);
    Object.defineProperty(object,key,{configurable:true,...descriptor});
    undo.push(() => saved ? Object.defineProperty(object,key,saved) : Reflect.deleteProperty(object,key));
  }
  function instrument(undo) {
    const src = ctx.array;
    assert.equal(Object.getPrototypeOf(src),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(src),["0","1","2","3","4","length"],path);
    const getter = Object.getOwnPropertyDescriptor(src,"length").get;
    watch(src,"length",{get:new Proxy(getter,{
      apply(fn,self,args) {
        assert.equal(phase,"length",path);
        assert.equal(self,src,path);
        assert.equal(args.length,0,path);
        const n = Reflect.apply(fn,self,args);
        assert.equal(n,5,path);
        phase = "get";
        return n;
      }
    })},undo);
    watch(ctx.log,"push",{value:new Proxy(ctx.log.push,{
      apply(fn,self,args) {
        assert.equal(phase,"log",path);
        assert.equal(self,ctx.log,path);
        assert.deepEqual(Array.from(args),[events[index]],path);
        const size = Reflect.apply(fn,self,args);
        assert.equal(size,index+1,path);
        assert.deepEqual(Array.from(self),events.slice(0,index+1),path);
        phase = "resize";
        return size;
      }
    })},undo);
    for (const [i,name] of events.entries()) {
      const value = src[i];
      assert.equal(value,ctx[name],path);
      watch(src,i,{get() {
        assert.equal(phase,"get",path);
        assert.equal(this,src,path);
        assert.equal(i,index,path);
        check();
        phase = "convert";
        return value;
      }},undo);
    }
    for (const name of ["grow","shrink"]) {
      const value = ctx[name];
      assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(value),["valueOf"],path);
      watch(value,"valueOf",{value:new Proxy(value.valueOf,{
        apply(fn,self,args) {
          assert.equal(phase,"convert",path);
          assert.equal(events[index],name,path);
          assert.equal(self,value,path);
          assert.equal(args.length,0,path);
          phase = "log";
          const result = Reflect.apply(fn,self,args);
          assert.equal(phase,"step",path);
          counters[name] += name === "grow" ? -1 : 1;
          check();
          assert.equal(result,counters[name],path);
          if (index < cells.length) cells[index] = result;
          ++index;
          phase = "get";
          return result;
        }
      })},undo);
    }
  }
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) {
      assert.equal(phase,"set",path);
      assert.equal(self,ctx.typedArray,path);
      assert.equal(Object.getPrototypeOf(self),ctx.Int8Array.prototype,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],ctx.array,path);
      assert.equal(ctx.rab.maxByteLength,10,path);
      assert.equal(ctx.rab.resizable,true,path);
      check();
      const undo = [];
      try {
        instrument(undo);
        phase = "length";
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        assert.equal(phase,"get",path);
        assert.equal(index,5,path);
        check();
        phase = "checkLog";
        return result;
      } finally {
        for (const restore of undo.reverse()) restore();
      }
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      const first = phase === "checkLog";
      if (!first) assert.equal(phase,"checkTarget",path);
      assert.equal(args[0],first ? ctx.log : ctx.typedArray,path);
      assert.deepEqual(Array.from(args[1]),first ? events : cells,path);
      const value = Reflect.apply(fn,self,args);
      phase = first ? "checkTarget" : "done";
      return value;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(phase,"done",path);
    assert.deepEqual(cells,[1,2,0,0],path);
    check();
  };
}
