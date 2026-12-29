import assert from "node:assert/strict";
import { Script } from "node:vm";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";
import { sha256 } from "./inventory.mjs";

const file = "test/built-ins/TypedArrayConstructors/ctors/typedarray-arg/src-typedarray-resizable-buffer.js";
export function typedRABOriginProfile(path) {
  if (path === file) return "typedRABOrigin";
}

export function typedRABOriginMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABOriginProfile(path),path);
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
}

export function typedRABOriginPlan(row,source,harness,profile) {
  typedRABOriginMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  verifyResizeHelpers(row,harness);
  return ctx => observe(ctx,row.path,constructors(ctx,row.path));
}

function big(C) { return C.name.includes("Big"); }
function units(C,values) { return big(C) ? values.map(BigInt) : values; }

function *source(C) {
  yield {op:"create",C};
  for (const [id,tail] of [[0,4],[2*C.BYTES_PER_ELEMENT,2],[0],
    [2*C.BYTES_PER_ELEMENT],[]].entries()) yield {op:"new",C,id,tail};
}

function span(values,id) {
  const offset = (id%2)*2;
  const invalid = values.length < (id < 2 ? 4 : offset);
  return {invalid,offset:invalid ? 0 : offset,
    cells:invalid ? [] : values.slice(offset,id < 2 ? 4 : values.length)};
}

function *history(roster) {
  for (const D of roster) for (const C of roster) {
    yield {op:"new",C:D,probe:true};
    yield {op:"new",C,probe:true};
    if (big(D) !== big(C)) continue;
    yield* source(C);
    let values = [0,0,0,0];
    for (const n of [4,3,1,0,6]) {
      if (values.length !== n) {
        const after = Array.from({length:n},(_,i) => values[i] ?? 0);
        yield {op:"resize",C,values,after};
        values = after;
      }
      if (n === 4 || n === 6) {
        for (let i=0;i<n;++i) {
          yield {op:"helper",C,values,value:i+1};
          values = values.slice();
          values[i] = i+1;
        }
      }
      for (let id=0;id<4;++id) {
        const selection = span(values,id);
        if (selection.invalid) yield {op:"catch"};
        yield {op:"new",C:D,id,values,...selection};
        if (!selection.invalid) {
          yield {op:"read",cells:selection.cells};
          yield {op:"assert",cells:selection.cells};
        }
      }
    }
  }
}

function wrap(base,key,apply) {
  base[key] = new Proxy(base[key],{apply});
}

// Install only after the original has run independently. Preserve NewTarget
// identity, even for subclasses. Buffer identity is checked across turns.
function observe(ctx,path,roster) {
  const entries = new Script("ctors",{filename:"typed-rab-origin.js"})
    .runInContext(ctx,{timeout:1000});
  const events = history(roster);
  const blocks = new Set();
  let s,expecting = false,errors = 0;
  function next(op) {
    const event = events.next().value;
    assert.equal(event?.op,op,path);
    return event;
  }
  function fresh(buffer) {
    assert.ok(!blocks.has(buffer),path);
    assert.equal(Object.getPrototypeOf(buffer),ctx.ArrayBuffer.prototype,path);
    blocks.add(buffer);
  }
  function image(values) {
    assert.equal(s.buffer.byteLength,values.length*s.width,path);
    assert.deepEqual(Array.from(s.views[4]),units(s.C,values),path);
  }
  wrap(ctx,"CreateResizableArrayBuffer",(fn,self,args) => {
    const {C} = next("create");
    const width = C.BYTES_PER_ELEMENT;
    assert.deepEqual(Array.from(args),[4*width,8*width],path);
    const buffer = Reflect.apply(fn,self,args);
    fresh(buffer);
    assert.equal(buffer.resizable,true,path);
    assert.equal(buffer.maxByteLength,8*width,path);
    s = {C,width,buffer,views:[]};
    return buffer;
  });
  wrap(ctx,"MayNeedBigInt",(fn,self,args) => {
    const {C,values,value} = next("helper");
    image(values);
    assert.equal(args.length,2,path);
    assert.equal(args[0],s.views[4],path);
    assert.equal(args[1],value,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,big(C) ? BigInt(value) : value,path);
    return result;
  });
  wrap(ctx.ArrayBuffer.prototype,"resize",(fn,self,args) => {
    const {values,after} = next("resize");
    assert.equal(self,s.buffer,path);
    assert.deepEqual(Array.from(args),[after.length*s.width],path);
    image(values);
    const result = Reflect.apply(fn,self,args);
    image(after);
    return result;
  });
  wrap(ctx.assert,"throws",(fn,self,args) => {
    next("catch");
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(expecting,false,path);
    expecting = true;
    const last = errors;
    const result = Reflect.apply(fn,self,args);
    expecting = false;
    assert.equal(errors,last+1,path);
    return result;
  });
  wrap(ctx,"ToNumbers",(fn,self,args) => {
    const {cells} = next("read");
    assert.equal(args.length,1,path);
    assert.equal(args[0],s.result,path);
    const actual = Reflect.apply(fn,self,args);
    assert.deepEqual(Array.from(actual),cells,path);
    s.actual = actual;
    return actual;
  });
  wrap(ctx.assert,"compareArray",(fn,self,args) => {
    const {cells} = next("assert");
    assert.equal(args.length,2,path);
    assert.equal(args[0],s.actual,path);
    assert.deepEqual(Array.from(args[1]),cells,path);
    return Reflect.apply(fn,self,args);
  });
  for (const [index,C] of roster.entries()) {
    entries[index] = new Proxy(C,{
      construct(target,args,nt) {
        const event = next("new");
        assert.equal(target,event.C,path);
        assert.equal(nt,entries[index],path);
        if (event.probe) {
          assert.equal(args.length,0,path);
          const result = Reflect.construct(C,args,C);
          assert.equal(Object.getPrototypeOf(result),C.prototype,path);
          assert.equal(result.length,0,path);
          fresh(result.buffer);
          return result;
        }
        const {id,tail,invalid,values,cells,offset} = event;
        if (tail) {
          assert.equal(args[0],s.buffer,path);
          assert.deepEqual(Array.from(args).slice(1),tail,path);
          const view = Reflect.construct(C,args,C);
          assert.equal(Object.getPrototypeOf(view),C.prototype,path);
          assert.equal(view.buffer,s.buffer,path);
          assert.ok(!s.views.includes(view),path);
          s.views[id] = view;
          return view;
        }
        const view = s.views[id];
        assert.equal(args.length,1,path);
        assert.equal(args[0],view,path);
        assert.equal(expecting,invalid,path);
        assert.equal(view.buffer,s.buffer,path);
        assert.deepEqual([view.byteOffset,view.length],[offset*s.width,cells.length],path);
        image(values);
        const snapshot = new Uint8Array(s.buffer).slice();
        let result;
        try {
          result = Reflect.construct(C,args,C);
        } catch (err) {
          assert.ok(invalid,path);
          assert.equal(Object.getPrototypeOf(err),ctx.TypeError.prototype,path);
          assert.deepEqual(new Uint8Array(s.buffer),snapshot,path);
          ++errors;
          throw err;
        }
        assert.ok(!invalid,path);
        assert.notEqual(result,view,path);
        assert.equal(Object.getPrototypeOf(result),C.prototype,path);
        fresh(result.buffer);
        assert.equal(result.buffer.resizable,false,path);
        assert.deepEqual([result.byteOffset,result.length,result.buffer.byteLength],
          [0,cells.length,cells.length*C.BYTES_PER_ELEMENT],path);
        assert.deepEqual(Array.from(result),units(C,cells),path);
        assert.deepEqual(new Uint8Array(s.buffer),snapshot,path);
        if (Object.getPrototypeOf(s.C.prototype) === C.prototype ||
            Object.getPrototypeOf(C.prototype) === s.C.prototype || s.C === C) {
          const p = offset*s.width;
          assert.deepEqual(new Uint8Array(result.buffer),snapshot.slice(p,p+cells.length*s.width),path);
        }
        s.result = result;
        return result;
      }
    });
  }
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(expecting,false,path);
    assert.ok(events.next().done,path);
    const matches = roster.filter(big).length ** 2 + roster.filter(C => !big(C)).length ** 2;
    assert.equal(errors,matches*8,path);
    assert.equal(blocks.size,2*roster.length**2+matches*13,path);
  };
}
