import assert from "node:assert/strict";
import { Script } from "node:vm";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";
import { sha256 } from "./inventory.mjs";

const file = "test/built-ins/TypedArray/prototype/set/typedarray-arg-src-backed-by-resizable-buffer.js";
export function typedRABSetSourceProfile(path) {
  if (path === file) return "typedRABSetSource";
}

export function typedRABSetSourceMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABSetSourceProfile(path),path);
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
}

export function typedRABSetSourcePlan(row,source,harness,profile) {
  typedRABSetSourceMetadata(row,profile);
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

function *seed(C,n,values) {
  for (let i=0;i<n;++i) {
    yield {op:"helper",C,values,value:i+1};
    values = values.slice();
    values[i] = i+1;
  }
  return values;
}

function *history(roster) {
  for (const fixed of [false,true]) for (const D of roster) for (const C of roster) {
    yield* source(C);
    let values = yield* seed(C,4,[0,0,0,0]);
    yield {op:"new",C:D,fixed,values};
    if (big(D) !== big(C)) continue;
    let before = [0,0,0,0,0,0];
    for (const n of [4,3,1,0,6]) {
      if (values.length !== n) {
        const after = Array.from({length:n},(_,i) => values[i] ?? 0);
        yield {op:"resize",values,after};
        values = after;
      }
      if (n === 6) values = yield* seed(C,6,values);
      const offsets = n === 4 ? [,,1,1] : n === 6 ? [,,0,1] :
        n < 2 ? [,,4-n,] : [];
      for (const id of n < 2 ? [0,1,3,2] : [0,1,2,3]) {
        const selected = span(values,id);
        const shift = offsets[id];
        const after = before.slice();
        for (const [j,v] of selected.cells.entries()) after[(shift ?? 0)+j] = v;
        const call = {D,id,shift,before,after,values,...selected};
        if (selected.invalid) yield {op:"catch"};
        if (big(D)) yield {op:"iterate",...call};
        if (!big(D) || !selected.invalid) yield {op:"set",...call};
        before = after;
        if (!selected.invalid || n === 3 && id === 1) {
          yield {op:"read",cells:before};
          yield {op:"assert",cells:before};
        }
      }
    }
  }
}

function wrap(base,key,apply) {
  base[key] = new Proxy(base[key],{apply});
}

// The original realm runs separately. Read snapshots by index without
// triggering the observed @@iterator on a typed source.
function observe(ctx,path,roster) {
  const entries = new Script("ctors",{filename:"typed-rab-set-source.js"})
    .runInContext(ctx,{timeout:1000});
  const events = history(roster);
  const blocks = new Set(), dense = new Set();
  const prototype = Object.getPrototypeOf(ctx.Uint8Array.prototype);
  let s,expecting = false,errors = 0,active;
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
  function read(view,C,values) {
    assert.equal(view.length,values.length,path);
    const isBig = big(C);
    for (let i=0;i<values.length;++i) {
      assert.equal(view[i],isBig ? BigInt(values[i]) : values[i],path);
    }
  }
  function image(values) {
    assert.equal(s.buffer.byteLength,values.length*s.width,path);
    read(s.views[4],s.C,values);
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
    assert.equal(args[0],s.target,path);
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
        const {id,tail,fixed,values} = event;
        const view = Reflect.construct(C,args,C);
        assert.equal(Object.getPrototypeOf(view),C.prototype,path);
        assert.equal(view.buffer,args[0],path);
        if (tail) {
          assert.equal(args[0],s.buffer,path);
          assert.deepEqual(Array.from(args).slice(1),tail,path);
          assert.ok(!s.views.includes(view),path);
          s.views[id] = view;
          return view;
        }
        image(values);
        assert.equal(args.length,1,path);
        fresh(view.buffer);
        assert.equal(view.buffer.resizable,!fixed,path);
        assert.equal(view.buffer.maxByteLength,(fixed ? 6 : 8)*C.BYTES_PER_ELEMENT,path);
        assert.equal(view.byteOffset,0,path);
        read(view,C,[0,0,0,0,0,0]);
        s.target = view;
        return view;
      }
    });
  }
  function before(event) {
    const {D,id,invalid,values,cells,offset,before} = event;
    assert.equal(expecting,invalid,path);
    assert.equal(s.views[id].buffer,s.buffer,path);
    assert.equal(s.views[id].byteOffset,offset*s.width,path);
    read(s.views[id],s.C,cells);
    image(values);
    read(s.target,D,before);
    const snapshot = new Uint8Array(s.buffer).slice();
    return fn => {
      let result;
      try {
        result = fn();
      } catch (err) {
        assert.ok(invalid,path);
        assert.equal(Object.getPrototypeOf(err),ctx.TypeError.prototype,path);
        assert.deepEqual(new Uint8Array(s.buffer),snapshot,path);
        read(s.target,D,before);
        ++errors;
        throw err;
      }
      assert.equal(invalid,false,path);
      assert.deepEqual(new Uint8Array(s.buffer),snapshot,path);
      return result;
    };
  }
  wrap(prototype,Symbol.iterator,(fn,self,args) => {
    const event = next("iterate");
    assert.equal(active,undefined,path);
    assert.equal(self,s.views[event.id],path);
    assert.equal(args.length,0,path);
    const it = before(event)(() => Reflect.apply(fn,self,args));
    active = {id:event.id,index:0,pending:false,done:false,values:units(event.D,event.cells)};
    wrap(it,"next",(fn,self,args) => {
      assert.equal(self,it,path);
      assert.equal(args.length,0,path);
      assert.equal(active.done,false,path);
      assert.equal(active.pending,false,path);
      const result = Reflect.apply(fn,self,args);
      const done = active.index === active.values.length;
      assert.equal(result.done,done,path);
      assert.equal(result.value,active.values[active.index],path);
      active.done = done;
      active.pending = !done;
      return result;
    });
    return it;
  });
  wrap(ctx,"BigInt",(fn,self,args) => {
    const result = Reflect.apply(fn,self,args);
    if (active) {
      assert.equal(active.pending,true,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],active.values[active.index],path);
      assert.equal(result,args[0],path);
      ++active.index;
      active.pending = false;
    }
    return result;
  });
  wrap(prototype,"set",(fn,self,args) => {
    const event = next("set");
    assert.equal(self,s.target,path);
    assert.equal(args.length,event.shift === undefined ? 1 : 2,path);
    assert.equal(args[1],event.shift,path);
    if (big(event.D)) {
      assert.equal(active.id,event.id,path);
      assert.equal(active.done,true,path);
      assert.ok(Array.isArray(args[0]) && !dense.has(args[0]),path);
      dense.add(args[0]);
      assert.deepEqual(Array.from(args[0]),active.values,path);
      for (let i=0;i<active.index;++i) assert.ok(Object.hasOwn(args[0],i),path);
      active = undefined;
    } else {
      assert.equal(args[0],s.views[event.id],path);
    }
    const result = before(event)(() => Reflect.apply(fn,self,args));
    assert.equal(result,undefined,path);
    read(self,event.D,event.after);
    return result;
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(expecting,false,path);
    assert.equal(active,undefined,path);
    assert.ok(events.next().done,path);
    const b = roster.filter(big).length;
    const matches = b**2 + (roster.length-b)**2;
    assert.equal(errors,2*matches*8,path);
    assert.equal(blocks.size,4*roster.length**2,path);
    assert.equal(dense.size,2*b**2*12,path);
  };
}
