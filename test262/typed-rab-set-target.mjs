import assert from "node:assert/strict";
import { Script } from "node:vm";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";
import { sha256 } from "./inventory.mjs";

const file = "test/built-ins/TypedArray/prototype/set/this-backed-by-resizable-buffer.js";
export function typedRABSetTargetProfile(path) {
  if (path === file) return "typedRABSetTarget";
}

export function typedRABSetTargetMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABSetTargetProfile(path),path);
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
}

export function typedRABSetTargetPlan(row,source,harness,profile) {
  typedRABSetTargetMetadata(row,profile);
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

function *compare(cells) {
  yield {op:"read",cells};
  yield {op:"assert",cells};
}

function *call(C,values,id,items,shift) {
  const selected = span(values,id);
  const fault = selected.invalid ? "TypeError" :
    (shift ?? 0)+items.length > selected.cells.length ? "RangeError" : undefined;
  const after = values.slice();
  if (!fault) {
    for (let j=0;j<items.length;++j) after[selected.offset+(shift ?? 0)+j] = items[j];
  } else {
    yield {op:"catch",fault};
  }
  const event = {C,id,values,after,shift,items,fault,...selected};
  if (big(C)) {
    if (selected.invalid) {
      yield {op:"trap",...event};
      return values;
    }
    yield {op:"iterate",...event};
  }
  yield {op:"set",...event};
  return after;
}

function *history(roster) {
  for (const C of roster) {
    yield* source(C);
    yield {op:"proxy"};
    let values = [0,0,0,0], value = 1;
    for (const n of [4,3,1,0,6]) {
      if (n !== values.length) {
        const after = Array.from({length:n},(_,i)=>values[i] ?? 0);
        yield {op:"resize",values,after};
        values = after;
      }
      for (const id of [0,1,3]) {
        if (span(values,id).invalid) yield* call(C,values,id,undefined,undefined);
      }
      if (n === 0) {
        yield* call(C,values,2,[0],undefined);
        yield* compare(values);
        continue;
      }
      if (n < 4) yield* compare(values);
      for (const id of [0,1,2,3]) {
        const {invalid,cells} = span(values,id);
        if (invalid) continue;
        for (const shift of [undefined,1]) {
          const available = cells.length-(shift ?? 0);
          if (available === 0) continue;
          const count = n === 6 && id >= 2 ? available : Math.min(available,2);
          const items = Array.from({length:count},()=>value++);
          values = yield* call(C,values,id,items,shift);
          yield* compare(values);
        }
        if (n === 1) continue;
        yield* call(C,values,id,Array(cells.length+1).fill(0),undefined);
        yield* call(C,values,id,Array(cells.length).fill(0),1);
        yield* compare(values);
      }
    }
    assert.equal(value,46);
  }
}

function argsList(args) {
  return Array.from({length:args.length},(_,i) => args[i]);
}

function wrap(base,key,apply) {
  base[key] = new Proxy(base[key],{apply});
}

// The raw realm runs untouched. In this second realm an OOB proxy
// case must fail either in the get trap before set (BigInt targets)
// or in set without any proxy read (Number targets).
function observe(ctx,path,roster) {
  const entries = new Script("ctors",{filename:"typed-rab-set-target.js"})
    .runInContext(ctx,{timeout:1000});
  const events = history(roster);
  const seen = new Set();
  let pending = events.next(),s,expected,active,errors = 0,late = 0;
  function next(op) {
    const event = pending.value;
    assert.equal(event?.op,op,path);
    pending = events.next();
    return event;
  }
  function image(values) {
    assert.equal(s.buffer.byteLength,values.length*s.width,path);
    assert.deepEqual(Array.from(s.views[4]),units(s.C,values),path);
  }
  function dense(arr,values) {
    assert.ok(Array.isArray(arr),path);
    assert.equal(arr.length,values.length,path);
    for (let i=0;i<values.length;++i) {
      const own = Object.getOwnPropertyDescriptor(arr,i);
      assert.equal(own.value,values[i],path);
    }
  }
  function checked(event,invoke) {
    assert.equal(expected,event.fault,path);
    image(event.values);
    const bytes = new Uint8Array(s.buffer).slice();
    try {
      const result = invoke();
      assert.equal(event.fault,undefined,path);
      assert.equal(result,undefined,path);
      image(event.after);
      return result;
    } catch (err) {
      assert.ok(event.fault,path);
      assert.equal(Object.getPrototypeOf(err),ctx[event.fault].prototype,path);
      assert.deepEqual(new Uint8Array(s.buffer),bytes,path);
      ++errors;
      throw err;
    }
  }
  wrap(ctx,"CreateResizableArrayBuffer",(fn,self,args) => {
    const {C} = next("create");
    const width = C.BYTES_PER_ELEMENT;
    assert.deepEqual(argsList(args),[4*width,8*width],path);
    const buffer = Reflect.apply(fn,self,args);
    assert.equal(buffer.resizable,true,path);
    assert.equal(buffer.maxByteLength,8*width,path);
    assert.ok(!seen.has(buffer),path);
    seen.add(buffer);
    s = {C,width,buffer,views:[]};
    return buffer;
  });
  for (const [index,C] of roster.entries()) {
    entries[index] = new Proxy(C,{
      construct(target,args,nt) {
        const event = next("new");
        assert.equal(target,event.C,path);
        assert.equal(nt,entries[index],path);
        assert.equal(args[0],s.buffer,path);
        assert.deepEqual(argsList(args).slice(1),event.tail,path);
        const view = Reflect.construct(C,args,C);
        assert.equal(Object.getPrototypeOf(view),C.prototype,path);
        assert.equal(view.buffer,s.buffer,path);
        assert.ok(!s.views.includes(view),path);
        s.views[event.id] = view;
        return view;
      }
    });
  }
  wrap(ctx.ArrayBuffer.prototype,"resize",(fn,self,args) => {
    const {values,after} = next("resize");
    assert.equal(self,s.buffer,path);
    assert.deepEqual(argsList(args),[after.length*s.width],path);
    image(values);
    const result = Reflect.apply(fn,self,args);
    image(after);
    return result;
  });
  wrap(ctx.assert,"throws",(fn,self,args) => {
    const {fault} = next("catch");
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx[fault],path);
    assert.equal(expected,undefined,path);
    expected = fault;
    const last = errors;
    const result = Reflect.apply(fn,self,args);
    expected = undefined;
    assert.equal(errors,last+1,path);
    return result;
  });
  wrap(ctx,"ToNumbers",(fn,self,args) => {
    const {cells} = next("read");
    assert.equal(args.length,1,path);
    assert.equal(args[0],s.views[4],path);
    image(cells);
    const actual = Reflect.apply(fn,self,args);
    dense(actual,cells);
    s.actual = actual;
    return actual;
  });
  wrap(ctx.assert,"compareArray",(fn,self,args) => {
    const {cells} = next("assert");
    assert.equal(args.length,2,path);
    assert.equal(args[0],s.actual,path);
    dense(args[1],cells);
    return Reflect.apply(fn,self,args);
  });
  ctx.Proxy = new Proxy(ctx.Proxy,{
    construct(fn,args) {
      next("proxy");
      const target = args[0], handler = args[1];
      assert.equal(args.length,2,path);
      wrap(handler,"get",(get,self,args) => {
        const event = next("trap");
        assert.equal(self,handler,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],target,path);
        assert.equal(args[1],Symbol.iterator,path);
        assert.equal(args[2],s.proxy,path);
        assert.equal(active,undefined,path);
        return checked(event,()=>Reflect.apply(get,self,args));
      });
      s.proxy = Reflect.construct(fn,args,fn);
      return s.proxy;
    }
  });
  ctx.Error = new Proxy(ctx.Error,{
    construct(fn,args,nt) {
      if (expected === "TypeError") ++late;
      return Reflect.construct(fn,args,nt);
    }
  });
  wrap(ctx.Array.prototype,Symbol.iterator,(fn,self,args) => {
    const it = Reflect.apply(fn,self,args);
    if (pending.value?.op !== "iterate") return it;
    const {items} = next("iterate");
    assert.equal(args.length,0,path);
    assert.equal(active,undefined,path);
    dense(self,items);
    active = {source:self,items,index:0,phase:"next"};
    wrap(it,"next",(fn,self,args) => {
      assert.equal(self,it,path);
      assert.equal(args.length,0,path);
      assert.equal(active.phase,"next",path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result.done,active.index === items.length,path);
      assert.equal(result.value,items[active.index],path);
      active.phase = result.done ? "done" : "cast";
      return result;
    });
    return it;
  });
  wrap(ctx,"BigInt",(fn,self,args) => {
    assert.equal(active?.phase,"cast",path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],active.items[active.index],path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,BigInt(args[0]),path);
    active.phase = "push";
    return result;
  });
  wrap(ctx.Array.prototype,"push",(fn,self,args) => {
    if (!active) return Reflect.apply(fn,self,args);
    assert.equal(active.phase,"push",path);
    if (!active.index) {
      assert.notEqual(self,active.source,path);
      assert.ok(!seen.has(self),path);
      seen.add(self);
      active.dense = self;
    }
    assert.equal(self,active.dense,path);
    assert.equal(self.length,active.index,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],BigInt(active.items[active.index]),path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,++active.index,path);
    active.phase = "next";
    return result;
  });
  wrap(Object.getPrototypeOf(ctx.Uint8Array.prototype),"set",(fn,self,args) => {
    const event = next("set");
    assert.equal(self,s.views[event.id],path);
    assert.equal(self.buffer,s.buffer,path);
    assert.equal(self.length,event.cells.length,path);
    assert.equal(self.byteOffset,event.offset*s.width,path);
    assert.equal(args.length,event.shift === undefined ? 1 : 2,path);
    assert.equal(args[1],event.shift,path);
    if (event.invalid) {
      assert.equal(args[0],s.proxy,path);
      assert.ok(!big(event.C),path);
    } else {
      if (big(event.C)) {
        assert.equal(active.phase,"done",path);
        assert.equal(args[0],active.dense,path);
        active = undefined;
      }
      dense(args[0],units(event.C,event.items));
    }
    return checked(event,()=>Reflect.apply(fn,self,args));
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(expected,undefined,path);
    assert.equal(active,undefined,path);
    assert.ok(pending.done,path);
    assert.equal(late,0,path);
    assert.equal(errors,roster.length*29,path);
  };
}
