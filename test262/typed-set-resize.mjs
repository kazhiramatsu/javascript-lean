import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

const root = "test/built-ins/TypedArray/prototype/set/";

// Each row describes a receiver, the triggering Get ordinal (0 denotes
// length), the new extent in cells, the source count and the assertions.
const plans = new Map([
  ["target-grow-mid-iteration",[
    [0,4,2,6,4,true],[2,2,1,6,2,true],[0,null,2,6,2,true],[2,null,1,6,2,true],
  ]],
  ["target-shrink-mid-iteration",[
    [0,4,2,3,4,false],[2,2,2,3,2,false],[0,null,2,3,2,true],[2,null,2,3,2,true],
    [2,null,1,1,2,false],
  ]],
  ["target-grow-source-length-getter",[
    [0,null,0,6,6,false],[2,null,0,6,4,false],
  ]],
  ["target-shrink-source-length-getter",[1,0].flatMap(n => [
    [0,4,0,3,n,false],[2,2,0,3,n,false],[0,null,0,3,n,n !== 0],
    [2,null,0,3,n,n !== 0],[2,null,0,1,n,false],
  ])],
].map(([name,rows]) => [root+name+".js",rows]));

export function typedSetResizeProfile(path) {
  if (plans.has(path)) return "typedSetResize";
}

export function typedSetResizeMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedSetResizeProfile(path),path);
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
}

export function typedSetResizePlan(row,source,harness,profile) {
  typedSetResizeMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  verifyResizeHelpers(row,harness);
  return ctx => observe(ctx,row.path,constructors(ctx,row.path));
}

function observe(ctx,path,roster) {
  const plan = plans.get(path);
  const stores = new WeakSet(), sources = new WeakSet();
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  let cursor = 0, s;
  const physical = () => {
    assert.deepEqual(Array.from(new s.C(s.buffer),Number),s.cells,path);
    if (s.receiver) {
      const len = visible();
      assert.equal(s.receiver.length,len,path);
      assert.deepEqual(Array.from({length:len},(_,i) => Number(s.receiver[i])),
        s.cells.slice(s.offset,s.offset+len),path);
    }
  };
  const visible = () => s.fixed === null ? Math.max(s.cells.length-s.offset,0) :
    s.cells.length < s.offset+s.fixed ? 0 : s.fixed;
  const finish = () => {
    if (s) {
      assert.equal(s.phase,"done",path);
      assert.equal(s.resizes,1,path);
      physical();
    }
  };
  ctx.CreateRabForTest = new Proxy(ctx.CreateRabForTest,{
    apply(fn,self,args) {
      finish();
      const C = roster[cursor % roster.length];
      const [offset,fixed,trigger,after,count,view] = plan[Math.floor(cursor++ / roster.length)];
      assert.equal(args.length,1,path);
      assert.equal(args[0],C,path);
      const width = C.BYTES_PER_ELEMENT;
      const buffer = Reflect.apply(fn,self,args);
      assert.ok(!stores.has(buffer),path);
      stores.add(buffer);
      assert.equal(buffer.byteLength,4*width,path);
      assert.equal(buffer.maxByteLength,8*width,path);
      const fails = count > (fixed ?? 4-offset);
      s = {C,offset,fixed,trigger,after,count,view,width,buffer,fails,cells:[0,2,4,6],
        phase:fails ? "throws" : "source",reads:0,resizes:0};
      physical();
      return buffer;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(s.phase,"throws",path);
      assert.equal(args[0],ctx.RangeError,path);
      s.phase = "source";
      const result = Reflect.apply(fn,self,args);
      assert.equal(s.phase,"caught",path);
      s.phase = "whole";
      return result;
    }
  });
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      assert.equal(s.phase,"resizing",path);
      assert.equal(self,s.buffer,path);
      assert.equal(s.reads,s.trigger,path);
      assert.equal(++s.resizes,1,path);
      assert.deepEqual(Array.from(args),[s.after*s.width],path);
      physical();
      const value = Reflect.apply(fn,self,args);
      assert.equal(value,undefined,path);
      s.cells = s.cells.slice(0,s.after);
      while (s.cells.length < s.after) s.cells.push(0);
      physical();
      s.phase = "resumed";
      return value;
    }
  });
  ctx.Proxy = new Proxy(ctx.Proxy,{
    construct(fn,args,target) {
      assert.equal(s.phase,"source",path);
      assert.equal(args.length,2,path);
      const [object,handler] = args;
      assert.ok(!sources.has(object) && !sources.has(handler),path);
      sources.add(object);
      sources.add(handler);
      assert.equal(Object.getPrototypeOf(object),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(object),[],path);
      assert.deepEqual(Reflect.ownKeys(handler),["get"],path);
      handler.get = new Proxy(handler.get,{
        apply(get,holder,values) {
          assert.equal(s.phase,"get",path);
          assert.equal(holder,handler,path);
          assert.equal(values.length,3,path);
          assert.equal(values[0],object,path);
          assert.equal(values[1],s.reads === 0 ? "length" : String(s.reads-1),path);
          assert.equal(values[2],s.proxy,path);
          physical();
          const resize = s.trigger === s.reads;
          s.phase = resize ? "resizing" : "no-resize";
          const result = Reflect.apply(get,holder,values);
          assert.equal(result,s.reads === 0 ? s.count : true,path);
          assert.equal(s.phase,resize ? "resumed" : "no-resize",path);
          physical();
          if (s.reads && s.reads <= visible()) s.cells[s.offset+s.reads-1] = 1;
          ++s.reads;
          s.phase = "get";
          return result;
        }
      });
      s.proxy = Reflect.construct(fn,args,target);
      s.phase = "call";
      return s.proxy;
    }
  });
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) {
      assert.equal(s.phase,"call",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],s.proxy,path);
      assert.equal(Object.getPrototypeOf(self),s.C.prototype,path);
      assert.equal(self.buffer,s.buffer,path);
      assert.equal(self.byteOffset,s.offset*s.width,path);
      s.receiver = self;
      physical();
      s.phase = "get";
      let result;
      try {
        result = Reflect.apply(fn,self,args);
      } catch (e) {
        assert.ok(s.fails,path);
        assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
        assert.equal(s.phase,"get",path);
        assert.equal(s.reads,1,path);
        physical();
        s.phase = "caught";
        throw e;
      }
      assert.ok(!s.fails,path);
      assert.equal(s.phase,"get",path);
      assert.equal(s.reads,s.count+1,path);
      assert.equal(result,undefined,path);
      physical();
      s.phase = s.view ? "view" : "whole";
      return result;
    }
  });
  ctx.ToNumbers = new Proxy(ctx.ToNumbers,{
    apply(fn,self,args) {
      assert.equal(args.length,1,path);
      const target = args[0];
      const view = s.phase === "view";
      if (view) assert.equal(target,s.receiver,path);
      else {
        assert.equal(s.phase,"whole",path);
        assert.notEqual(target,s.receiver,path);
        assert.equal(Object.getPrototypeOf(target),s.C.prototype,path);
        assert.equal(target.buffer,s.buffer,path);
        assert.equal(target.byteOffset,0,path);
      }
      s.expected = view ? s.cells.slice(s.offset,s.offset+visible()) : s.cells.slice();
      s.actual = Reflect.apply(fn,self,args);
      assert.deepEqual(Array.from(s.actual),s.expected,path);
      s.phase = view ? "assert-view" : "assert-whole";
      return s.actual;
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      const view = s.phase === "assert-view";
      if (!view) assert.equal(s.phase,"assert-whole",path);
      assert.equal(args[0],s.actual,path);
      assert.deepEqual(Array.from(args[1]),s.expected,path);
      const out = Reflect.apply(fn,self,args);
      s.phase = view ? "whole" : "done";
      return out;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    finish();
    assert.equal(cursor,plan.length*roster.length,path);
  };
}
