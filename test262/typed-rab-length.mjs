import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

const root = "test/built-ins/TypedArray/";
const paired = "prototype/resizable-and-fixed-have-same-prototype.js";
const ranged = /^prototype\/(?:byteOffset\/resized-out-of-bounds|(?:byteLength|length)\/(?:resizable-buffer-assorted|resized-out-of-bounds-[12]))\.js$/;
const tracking = /^resizable-buffer-length-tracking-[12]\.js$/;

export function typedRABLengthProfile(path) {
  if (!path.startsWith(root)) return;
  const relative = path.slice(root.length);
  if (ranged.test(relative)) return "typedRABLength";
  if (relative === paired || tracking.test(relative)) return "typedRABTracking";
}

export function typedRABLengthMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABLengthProfile(path),path);
  const includes = ["resizableArrayBufferUtils.js"];
  if (profile === "typedRABLength") includes.unshift("compareArray.js");
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
}

// Each slot is a distinct saved receiver. The expected events depend
// only on the pinned script path, element widths and helper roster.
function schedule(path,roster) {
  const relative = path.slice(root.length);
  const assortment = relative.endsWith("-assorted.js");
  const pair = relative === paired;
  const automatic = tracking.test(relative);
  const queried = relative.split("/")[1];
  const shifted = relative.endsWith("-2.js") || queried === "byteOffset";
  const start = shifted ? 8 : 0;
  const sizes = pair || assortment ? [40] :
    automatic ? (shifted ? [16,40,20,7,0,8,9,40] : [16,40,19,1,0,8,40]) :
    shifted ? [20,10,16,40] : [16,2,8,40];
  const events = [];
  const read = (C,slot,size,offset,count,property,fixedBuffer=false) => {
    const w = C.BYTES_PER_ELEMENT;
    const inside = offset <= size && (count === undefined || offset + count*w <= size);
    const length = inside ? count ?? Math.floor((size-offset)/w) : 0;
    const values = {length,byteLength:length*w,byteOffset:inside ? offset : 0};
    const view = {C,slot,size,property,fixedBuffer,values};
    events.push(view);
    if (property === "buffer") events.push({property:"compareArray"});
    else if (property !== "__proto__") events.push({property:"sameValue",value:values[property]});
  };
  for (const [round,size] of sizes.entries()) {
    if (round) events.push({property:"resize",size});
    for (const [id,C] of roster.entries()) {
      const w = C.BYTES_PER_ELEMENT;
      if (pair) {
        read(C,id*2,80,0,3,"__proto__",true);
        read(C,id*2+1,size,0,3,"__proto__");
        events.push({property:"sameValue",value:C.prototype});
      } else if (assortment) {
        const cases = [[0,3],[0,0],[2*w,3],[2*w,0],[0],[8],[40]];
        for (const [at,[offset,count]] of cases.entries()) {
          read(C,id*7+at,size,offset,count,"buffer");
          read(C,id*7+at,size,offset,count,queried);
        }
      } else if (automatic) {
        read(C,id,size,start,undefined,"length");
        read(C,id,size,start,undefined,"byteLength");
        if (shifted) read(C,id,size,start,undefined,"byteOffset");
      } else {
        read(C,id,size,start,8/w,queried);
      }
    }
  }
  return {events,pair,initial:sizes[0],maximum:pair || assortment ? 80 : 40};
}

function observe(ctx,path,roster) {
  const {events,pair,initial,maximum} = schedule(path,roster);
  const shared = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const native = Object.fromEntries(["length","byteLength","byteOffset","buffer"].map(key =>
    [key,Object.getOwnPropertyDescriptor(shared,key).get]));
  const views = new Map(), seen = new Set();
  let cursor = 0, buffer, other;
  function next(property) {
    assert.ok(buffer && cursor < events.length,path);
    const event = events[cursor++];
    assert.equal(property,event.property,path);
    return event;
  }
  ctx.CreateResizableArrayBuffer = new Proxy(ctx.CreateResizableArrayBuffer,{
    apply(fn,self,args) {
      assert.equal(buffer,undefined,path);
      assert.deepEqual(Array.from(args),[initial,maximum],path);
      buffer = Reflect.apply(fn,self,args);
      assert.equal(buffer.byteLength,initial,path);
      assert.equal(buffer.maxByteLength,maximum,path);
      assert.equal(buffer.resizable,true,path);
      return buffer;
    },
  });
  const ab = ctx.ArrayBuffer.prototype;
  ab.resize = new Proxy(ab.resize,{
    apply(fn,self,args) {
      const {size} = next("resize");
      assert.equal(self,buffer,path);
      assert.deepEqual(Array.from(args),[size],path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      assert.equal(buffer.byteLength,size,path);
      return out;
    },
  });
  for (const property of pair ? ["__proto__"] : Object.keys(native)) {
    const target = pair ? ctx.Object.prototype : shared;
    const descriptor = Object.getOwnPropertyDescriptor(target,property);
    Object.defineProperty(target,property,{...descriptor,get() {
      const {C,slot,size,values,fixedBuffer} = next(property);
      if (!views.has(slot)) {
        assert.ok(!seen.has(this),path);
        views.set(slot,this);
        seen.add(this);
      }
      assert.equal(this,views.get(slot),path);
      assert.equal(Object.getPrototypeOf(this),C.prototype,path);
      const store = Reflect.apply(native.buffer,this,[]);
      if (fixedBuffer) {
        other ??= store;
        assert.equal(store,other,path);
        assert.notEqual(store,buffer,path);
        assert.equal(store.resizable,false,path);
      } else assert.equal(store,buffer,path);
      assert.equal(store.byteLength,size,path);
      for (const [key,value] of Object.entries(values))
        assert.equal(Reflect.apply(native[key],this,[]),value,path);
      const result = Reflect.apply(descriptor.get,this,[]);
      const expected = pair ? C.prototype : property === "buffer" ? buffer : values[property];
      assert.equal(result,expected,path);
      return result;
    }});
  }
  for (const method of ["sameValue","compareArray"]) {
    ctx.assert[method] = new Proxy(ctx.assert[method],{
      apply(fn,self,args) {
        const event = next(method);
        const expected = method === "compareArray" ? buffer : event.value;
        assert.equal(args.length,2,path);
        assert.equal(args[0],expected,path);
        assert.equal(args[1],expected,path);
        return Reflect.apply(fn,self,args);
      },
    });
  }
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(cursor,events.length,path);
    assert.ok(buffer,path);
  };
}

export function typedRABLengthPlan(row,source,harness,profile) {
  const {path} = row;
  typedRABLengthMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  verifyResizeHelpers(row,harness,profile === "typedRABLength");
  return ctx => observe(ctx,path,constructors(ctx,path));
}
