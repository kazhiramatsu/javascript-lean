import assert from "node:assert/strict";
import { immutableBufferVM } from "./immutable-buffer-vm.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/slice/species-returns-immutable-arraybuffer.js",{"sha256":"e6358db91e92cfcdad412699f4b157f4520d5823170af348893cd613b0368f56","kind":"species-returns-immutable-arraybuffer","profile":"typedImmutableBufferSlice","shared":false,"probes":4,"detaches":0,"features":["Symbol.species","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/modify-source-after-return.js",{"sha256":"be3ff3746abbf013d5aaa52d22b2dcbb7e9d14d440c79ace06563d945d29195d","kind":"modify-source-after-return","profile":"typedImmutableBufferSliceDetach","shared":false,"probes":7,"detaches":1,"features":["immutable-arraybuffer"],"includes":["compareArray.js","detachArrayBuffer.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/this-becomes-detached.js",{"sha256":"86f80edaf234f3c3e1baf6c50f74301e4cd4eeb7d8203023b93ae57bcd0bf0d9","kind":"this-becomes-detached","profile":"typedImmutableBufferSliceDetach","shared":false,"probes":3,"detaches":1,"features":["immutable-arraybuffer"],"includes":["compareArray.js","detachArrayBuffer.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/this-grows.js",{"sha256":"0afb54f4a26dc8ee06f3e7de6c7d805fe40b1c87d2d4316d16b7311645ad340e","kind":"this-grows","profile":"typedImmutableBufferSlice","shared":false,"probes":2,"detaches":0,"features":["resizable-arraybuffer","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/this-is-not-detached.js",{"sha256":"aacc655eb0d1a2fef38ab9c4dcad62dcf24534e1c70d1e2fa42c43f974a6d317","kind":"this-is-not-detached","profile":"typedImmutableBufferSliceDetach","shared":false,"probes":2,"detaches":1,"features":["immutable-arraybuffer"],"includes":["compareArray.js","detachArrayBuffer.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/this-shrinks.js",{"sha256":"195de3b57629aeac130bd260a32d514baf4b6fa4ac22dae8fde67bc9a063684d","kind":"this-shrinks","profile":"typedImmutableBufferSliceDetach","shared":false,"probes":4,"detaches":1,"features":["resizable-arraybuffer","immutable-arraybuffer"],"includes":["compareArray.js","detachArrayBuffer.js"]}],
]);

const isSpecies = "species-returns-immutable-arraybuffer";
const isModify = "modify-source-after-return";
const isGrow = "this-grows";
const isShrink = "this-shrinks";
const isEarly = "this-is-not-detached";
const isDuring = "this-becomes-detached";

function prepare(ctx,spec,path) {
  if (!spec.detaches) return;
  const events = [], proto = ctx.ArrayBuffer.prototype;
  const native = proto.transfer;
  Object.defineProperty(ctx,"$262",{value:Object.freeze({
    detachArrayBuffer(x) {
      assert.equal(x.detached,false,path);
      assert.equal(x.immutable,false,path);
      const length = x.byteLength;
      Reflect.apply(native,x,[0]);
      assert.equal(x.detached,true,path);
      assert.equal(x.byteLength,0,path);
      events.push({x,length});
    },
  })});
  return () => {
    const b = spec.kind===isEarly ? ctx.detached : spec.kind===isDuring ? ctx.ab : ctx.source;
    assert.equal(events.length,1,path);
    assert.equal(events[0].x,b,path);
    const n = spec.kind===isModify ? 4 : spec.kind===isShrink ? 5 : 8;
    assert.equal(events[0].length,n,path);
  };
}

function instrument(ctx,spec,path) {
  const proto = ctx.ArrayBuffer.prototype, kind = spec.kind;
  const argsSeen = new WeakSet(), calls = [], changes = [], casts = [], tests = [];
  const images = new Set(), views = new Set(), species = [];
  const image = x => [x.byteLength,x.maxByteLength,x.resizable,x.immutable,x.detached];
  const firstEight = [1,2,3,4,5,6,7,8], ramp = [...firstEight,9,10];
  const snapshot = x => [...new ctx.Uint8Array(x)];
  const monitor = (obj,key,apply) => {
    const d = Object.getOwnPropertyDescriptor(obj,key);
    Object.defineProperty(obj,key,{...d,value:new Proxy(d.value,{apply})});
  };
  // Wrap only the unobserved own valueOf of the original argument object.
  // Guard repeated uses of start, and preserve the actual argument receiver.
  const watch = (args,buffer) => {
    args.forEach((arg,i) => {
      if (typeof arg !== "object" || argsSeen.has(arg)) return;
      argsSeen.add(arg);
      monitor(arg,"valueOf",(fn,self,a) => {
        assert.equal(self,arg,path);
        assert.equal(a.length,0,path);
        const before = image(buffer);
        const n = Reflect.apply(fn,self,a);
        casts.push([i,n,before[0],buffer.byteLength,buffer.detached]);
        return n;
      });
    });
  };

  monitor(proto,"resize",(fn,self,a) => {
    assert.equal(self,ctx.source,path);
    assert.equal(a.length,1,path);
    const before = snapshot(self);
    const out = Reflect.apply(fn,self,a);
    assert.equal(out,undefined,path);
    const expected = Array.from({length:a[0]},(_,i) => before[i] ?? 0);
    assert.deepEqual(snapshot(self),expected,path);
    changes.push([before.length,a[0]]);
    return out;
  });

  monitor(proto,"sliceToImmutable",(fn,self,args) => {
    const source = kind===isEarly ? ctx.detached : kind===isDuring ? ctx.ab :
      kind===isSpecies ? ctx.arrayBuffer : ctx.source;
    assert.equal(self,source,path);
    const call = {before:image(self),args:[...args]};
    calls.push(call);
    watch(args,self);
    try {
      const x = Reflect.apply(fn,self,args);
      call.result = x;
      assert.equal(Object.getPrototypeOf(x),proto,path);
      assert.notEqual(x,self,path);
      assert.ok(!images.has(x),path);
      images.add(x);
      const n = kind===isGrow || kind===isShrink ? 3 : 8;
      assert.deepEqual(image(x),[n,n,false,true,false],path);
      assert.deepEqual(snapshot(x),n===3 ? [4,5,6] :
        kind===isSpecies ? Array(8).fill(0) : firstEight,path);
      return x;
    } catch (e) {
      const why = Object.getPrototypeOf(e);
      assert.ok(why===ctx.TypeError.prototype || why===ctx.RangeError.prototype,path);
      call.error = why===ctx.TypeError.prototype ? "TypeError" : "RangeError";
      throw e;
    } finally {
      call.after = image(self);
    }
  });

  if (kind===isSpecies) {
    let tracked;
    monitor(proto,"slice",(fn,self,a) => {
      assert.equal(self,ctx.arrayBuffer,path);
      const replacement = ctx.speciesConstructor;
      const key = ctx.Symbol.species;
      assert.equal(self.constructor,replacement,path);
      if (!tracked) {
        const entry = Object.getOwnPropertyDescriptor(replacement,key);
        tracked = new Proxy(entry.value,{construct(target,args,nt) {
          assert.equal(nt,tracked,path);
          assert.equal(args.length,1,path);
          assert.equal(calls.length,species.length,path);
          species.push([args[0],[...ctx.calls]]);
          const out = Reflect.construct(target,args,nt);
          assert.equal(out,calls.at(-1).result,path);
          return out;
        }});
        Object.defineProperty(replacement,key,{...entry,value:tracked});
      }
      assert.equal(replacement[key],tracked,path);
      watch(a,self);
      try { Reflect.apply(fn,self,a); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
        assert.equal(self.detached,false,path);
        throw e;
      }
      assert.fail("mutable slice accepted an immutable result");
    });
  }

  for (const name of ["sameValue","throws","compareArray"]) {
    monitor(ctx.assert,name,(fn,self,a) => {
      const record = {name};
      if (name==="throws") {
        assert.ok(a[0]===ctx.TypeError || a[0]===ctx.RangeError,path);
        record.error = a[0].name;
      }
      if (name==="sameValue") record.value = a[0];
      if (name==="compareArray") {
        record.array = [...a[0]];
        assert.deepEqual(record.array,[...a[1]],path);
        if (kind===isModify || kind===isGrow || kind===isShrink) {
          assert.equal(a[0].buffer,ctx.dest,path);
          assert.equal(ctx.dest,calls[0].result,path);
          assert.equal(Object.getPrototypeOf(a[0]),ctx.Uint8Array.prototype,path);
          if (kind===isModify) {
            const i = tests.length;
            assert.equal(a[1],ctx.expectContents,path);
            if (i===0 || i%2===1) assert.equal(a[0],ctx.destView,path);
            else assert.ok(!views.has(a[0]),path);
            views.add(a[0]);
            const expected = i===0 ? firstEight : [86,2,3,4,5,6,7,8];
            if (i<5) assert.deepEqual(snapshot(ctx.source),expected.slice(0,i<3 ? 8 : 4),path);
            else assert.equal(ctx.source.detached,true,path);
          } else {
            assert.deepEqual(snapshot(ctx.source),kind===isGrow ? [...ramp,0,0] : firstEight,path);
          }
        } else assert.equal(a[0],ctx.calls,path);
      }
      const returned = Reflect.apply(fn,self,a);
      tests.push(record);
      return returned;
    });
  }
  return () => {
    const timeline = tests.map(e => e.array ?? e.error ?? e.value);
    const successes = calls.map(c => c.error ?? "ok");
    const bounds = calls.map(c => [c.before[0],c.after[0],c.after[4]]);
    const order = ["start.valueOf","end.valueOf"];
    if (kind===isSpecies) {
      assert.deepEqual(successes,["ok","ok"],path);
      assert.deepEqual(timeline,["TypeError",["Symbol.species(8)"],
        "TypeError",[...order,"Symbol.species(1)"]],path);
      assert.deepEqual(species,[[8,[]],[1,order]],path);
      assert.deepEqual(casts,[[0,1,8,8,false],[1,2,8,8,false]],path);
      assert.deepEqual(bounds,[[8,8,false],[8,8,false]],path);
      assert.deepEqual(changes,[],path);
    } else if (kind===isModify) {
      assert.deepEqual(successes,["ok"],path);
      assert.deepEqual(timeline,Array(7).fill(firstEight),path);
      assert.deepEqual(bounds,[[8,8,false]],path);
      assert.deepEqual(changes,[[8,4]],path);
      assert.deepEqual(casts,[],path);
      assert.equal(views.size,4,path);
    } else if (kind===isEarly || kind===isDuring) {
      const early = kind===isEarly;
      assert.deepEqual(successes,["TypeError"],path);
      assert.deepEqual(timeline,early ? ["TypeError",[]] : ["function","TypeError",order],path);
      assert.deepEqual(casts,early ? [] : [[0,0,8,8,false],[1,1,8,0,true]],path);
      assert.deepEqual(bounds,[[early ? 0 : 8,0,true]],path);
      assert.deepEqual(changes,[],path);
    } else if (kind===isGrow) {
      assert.deepEqual(successes,["ok"],path);
      assert.deepEqual(timeline,[[4,5,6],12],path);
      assert.deepEqual(bounds,[[10,12,false]],path);
      assert.deepEqual(changes,[[10,11],[11,12]],path);
      assert.deepEqual(casts,[[0,-7,10,11,false],[1,-4,11,12,false]],path);
    } else {
      assert.equal(kind,isShrink,path);
      assert.deepEqual(successes,["ok","RangeError","TypeError"],path);
      assert.deepEqual(timeline,[[4,5,6],8,"RangeError","TypeError"],path);
      assert.deepEqual(bounds,[[10,8,false],[10,5,false],[10,0,true]],path);
      assert.deepEqual(changes,[[10,9],[9,8],[8,10],[10,9],[9,5],[5,10],[10,5]],path);
      assert.deepEqual(casts,[[0,-7,10,9,false],[1,-4,9,8,false],
        [0,-7,10,9,false],[1,-4,9,5,false],[1,6,10,0,true]],path);
      assert.equal(calls[2].args[0],0,path);
      assert.equal(calls[0].args[0],calls[1].args[0],path);
      assert.deepEqual(snapshot(ctx.dest),[4,5,6],path);
    }
    return tests.length;
  };
}

export const { identify:typedImmutableBufferSliceProfile, metadata:typedImmutableBufferSliceMetadata,
  observe:observeTypedImmutableBufferSlice } = immutableBufferVM(import.meta.url,cases,instrument,prepare);
