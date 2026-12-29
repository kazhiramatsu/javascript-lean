import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const directory = /^test\/built-ins\/TypedArrayConstructors\/internals\/(HasProperty\/|OwnPropertyKeys\/integer-indexes-)resizable-array-buffer-(auto|fixed)\.js$/;

export const typedOwnResizeProfile = path => directory.test(path) ? "typedOwnResize" : undefined;

export function typedOwnResizeMetadata(row,profile) {
  assert.equal(profile,"typedOwnResize",row.path);
  assert.equal(typedOwnResizeProfile(row.path),profile,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Reflect","TypedArray","resizable-arraybuffer"],
      ["testTypedArray.js"],Array.from(helpers.keys())],row.path);
}

export function typedOwnResizePlan(row,source,harness,profile) {
  typedOwnResizeMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const [,operation,mode] = directory.exec(row.path);
  return ctx => observe(ctx,row.path,operation === "HasProperty/",mode === "fixed");
}

function observe(ctx,path,has,fixed) {
  const roster = factoryRoster(ctx,false,true);
  const schedule = fixed ? [5,3,2] : [5,3,1,0];
  const op = has ? "has" : "ownKeys";
  const fresh = new Set();
  let calls = 0, cursor = 0, active, first = true, failure;
  function receiver(view) {
    const a = active;
    assert.equal(a.phase,"read",path);
    if (!a.view) {
      assert.ok(!fresh.has(view) && !fresh.has(view.buffer),path);
      fresh.add(view);
      fresh.add(view.buffer);
      a.view = view;
      a.buffer = view.buffer;
      assert.equal(Object.getPrototypeOf(view),a.ctor.prototype,path);
      assert.equal(Object.getPrototypeOf(a.buffer),ctx.ArrayBuffer.prototype,path);
    }
    assert.equal(view,a.view,path);
    assert.equal(view.buffer,a.buffer,path);
    assert.equal(a.buffer.maxByteLength,a.width*5,path);
    assert.equal(a.buffer.byteLength,a.width*a.size,path);
    assert.equal(a.buffer.resizable,true,path);
    const valid = a.size >= (fixed ? 3 : 1);
    const count = valid ? (fixed ? 2 : a.size-1) : 0;
    assert.equal(view.byteOffset,valid ? a.width : 0,path);
    assert.equal(view.byteLength,count*a.width,path);
    assert.equal(view.length,count,path);
    return count;
  }
  ctx.Reflect[op] = new Proxy(ctx.Reflect[op],{
    apply(fn,self,args) {
      assert.equal(self,ctx.Reflect,path);
      assert.equal(args.length,has ? 2 : 1,path);
      const n = receiver(args[0]);
      const result = Reflect.apply(fn,self,args);
      if (has) {
        const i = active.values.length;
        assert.equal(args[1],i,path);
        assert.equal(result,i<n,path);
        active.values.push(result);
        if (i === 4) active.phase = "join";
      } else {
        assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
        assert.ok(Array.isArray(result),path);
        active.keys = result;
        active.values = Array.from({length:n},(_,i) => String(i));
        assert.deepEqual(Array.from(result),active.values,path);
        active.phase = "join";
      }
      return result;
    }
  });
  ctx.Array.prototype.join = new Proxy(ctx.Array.prototype.join,{
    apply(fn,self,args) {
      if (!active) return Reflect.apply(fn,self,args);
      assert.equal(active.phase,"join",path);
      assert.deepEqual(Array.from(args),[","],path);
      assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
      if (!has) assert.equal(self,active.keys,path);
      assert.deepEqual(Array.from(self),active.values,path);
      const text = Reflect.apply(fn,self,args);
      assert.equal(text,active.values.join(","),path);
      active.phase = "assert";
      return text;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      if (first) {
        assert.deepEqual(Array.from(args),["function","function"],path);
        first = false;
      } else {
        assert.equal(active.phase,"assert",path);
        const text = active.values.join(",");
        assert.deepEqual(Array.from(args).slice(0,2),[text,text],path);
        active.phase = active.i === schedule.length ? "done" : "resize";
      }
      return Reflect.apply(fn,self,args);
    }
  });
  const buffer = ctx.ArrayBuffer.prototype;
  buffer.resize = new Proxy(buffer.resize,{
    apply(fn,self,args) {
      // The script catches *any* throw here. Preserve observer failures
      // for a second check outside the try block.
      let nativeError;
      try {
        const a = active;
        assert.equal(a.phase,"resize",path);
        assert.equal(self,a.buffer,path);
        const next = schedule[a.i++];
        assert.deepEqual(Array.from(args),[a.width*next],path);
        try {
          const result = Reflect.apply(fn,self,args);
          assert.equal(result,undefined,path);
          a.size = next;
        } catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
          nativeError = error;
        }
        assert.equal(self.byteLength,a.width*a.size,path);
        a.values = [];
        a.phase = "read";
      } catch (error) {
        failure ??= error;
        throw error;
      }
      if (nativeError) throw nativeError;
    }
  });
  const helper = "testWithTypedArrayConstructors";
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(first,false,path);
      assert.equal(calls++,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {ctor:row.ctor,width:row.ctor.BYTES_PER_ELEMENT,i:0,size:4,phase:"read",values:[]};
          const out = Reflect.apply(body,that,pair);
          if (failure) throw failure;
          assert.equal(active.phase,"done",path);
          assert.equal(out,undefined,path);
          active = undefined;
          return out;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    if (failure) throw failure;
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}
