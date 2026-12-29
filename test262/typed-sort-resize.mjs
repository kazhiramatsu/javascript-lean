import assert from "node:assert/strict";
import { Script } from "node:vm";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";
import { sha256 } from "./inventory.mjs";
import { checkImage } from "./resize-edit.mjs";

const file = /^test\/built-ins\/TypedArray\/prototype\/sort\/(comparefn-resizable-buffer|resizable-buffer-default-comparator)\.js$/;

export function typedSortResizeProfile(path) {
  if (file.test(path)) return "typedSortResize";
}

export function typedSortResizeMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedSortResizeProfile(path),path);
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
}

export function typedSortResizePlan(row,source,harness,profile) {
  typedSortResizeMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  verifyResizeHelpers(row,harness);
  const custom = file.exec(row.path)[1] === "comparefn-resizable-buffer";
  return ctx => observe(ctx,row.path,custom,constructors(ctx,row.path));
}

const borrowedFile = /^test\/built-ins\/Array\/prototype\/sort\/(comparefn-resizable-buffer|resizable-buffer-default-comparator)\.js$/;

export function arraySortResizeProfile(path) {
  if (borrowedFile.test(path)) return "arraySortResize";
}

export function arraySortResizeMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === arraySortResizeProfile(path),path);
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
}

export function arraySortResizePlan(row,source,harness,profile) {
  arraySortResizeMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  verifyResizeHelpers(row,harness);
  const custom = borrowedFile.exec(row.path)[1] === "comparefn-resizable-buffer";
  return ctx => observe(ctx,row.path,custom,constructors(ctx,row.path),true);
}

function order(custom,a,b,borrowed=false) {
  if (borrowed && !custom) {
    const x = String(a), y = String(b);
    return x < y ? -1 : x > y ? 1 : 0;
  }
  const x = Number(a), y = Number(b);
  return Math.sign(custom && x % 2 !== y % 2 ? y % 2 - x % 2 : x - y);
}

// Precompute every effect except the engine's permitted sequence of
// pure comparison calls. Validate each such call inside the sort hook.
function schedule(C,custom,borrowed) {
  const width = C.BYTES_PER_ELEMENT;
  const scalar = C.name.includes("Big") ? BigInt : Number;
  const events = [];
  let values = Array(4).fill(scalar(0));
  const push = (op,extra={}) => events.push({op,values,...extra});
  push("create");
  push("new",{id:0,tail:[0,4]});
  push("new",{id:1,tail:[2*width,2]});
  push("new",{id:2,tail:[0]});
  push("new",{id:3,tail:[2*width]});
  push("new",{id:4,tail:[0]});
  for (const size of [4,3,1,0,6]) {
    if (size !== 4) {
      const after = Array.from({length:size},(_,i) => values[i] ?? scalar(0));
      push("resize",{after});
      values = after;
    }
    const kinds = (custom || borrowed) && size < 2 ? [0,1,3,2] : [0,1,2,3];
    for (const kind of kinds) {
      const start = 2*(kind % 2);
      const bad = size < (kind < 2 ? 4 : start);
      const write = borrowed
        ? size >= 4 || kind === 0 || (kind === 3 && size === 3) || (custom && kind === 2)
        : !custom || !bad || kind === 0;
      if (write) {
        for (let i = 0; i < size; ++i) {
          const n = 10 - (custom ? i : 2*i);
          push("convert",{n,x:scalar(n)});
          values = values.slice();
          values[i] = scalar(n);
        }
      }
      if (bad && !borrowed) push("catch");
      const length = bad ? 0 : (kind < 2 ? 4 : size)-start;
      const slice = values.slice(start,start+length);
      const after = values.slice();
      after.splice(start,length,...slice.slice().sort((a,b) => order(custom,a,b,borrowed)));
      push("call",{kind,bad,start,length,slice,after});
      values = after;
      const read = borrowed
        ? !custom || size !== 0 || kind === 2
        : !bad || custom && size !== 0;
      if (read) {
        const data = values.map(Number);
        push("numbers",{id:4,data});
        push("assert",{data});
      }
    }
  }
  return events;
}

// The first run uses unmodified harness and constructors. This second
// realm preserves targets and receivers and checks live bytes throughout.
function observe(ctx,path,custom,roster,borrowed=false) {
  const entries = new Script("ctors",{filename:"typed-sort-resize.js"})
    .runInContext(ctx,{timeout:1000});
  const programs = roster.map(C => schedule(C,custom,borrowed));
  const seen = new Set();
  let index = -1, pc = 0, caught = 0, active = false, s;
  const image = values => checkImage(path,s.C,s.buffer,values);
  function next(op) {
    const event = programs[index][pc++];
    assert.equal(event?.op,op,path);
    if (op !== "create") image(event.values);
    return event;
  }
  function wrap(base,key,apply) {
    base[key] = new Proxy(base[key],{apply});
  }
  wrap(ctx,"CreateResizableArrayBuffer",(fn,self,args) => {
    if (s) assert.equal(pc,programs[index].length,path);
    const C = roster[++index], width = C.BYTES_PER_ELEMENT;
    pc = 0;
    const create = next("create");
    assert.deepEqual(Array.from(args),[4*width,8*width],path);
    const buffer = Reflect.apply(fn,self,args);
    assert.equal(buffer.resizable,true,path);
    assert.equal(buffer.maxByteLength,8*width,path);
    assert.ok(!seen.has(buffer),path);
    seen.add(buffer);
    s = {C,width,buffer,views:[]};
    image(create.values);
    return buffer;
  });
  for (const [i,C] of roster.entries()) {
    entries[i] = new Proxy(C,{
      construct(target,args,newTarget) {
        const event = next("new");
        assert.equal(i,index,path);
        assert.equal(target,s.C,path);
        assert.equal(newTarget,entries[i],path);
        assert.equal(args[0],s.buffer,path);
        assert.deepEqual(Array.from(args).slice(1),event.tail,path);
        const result = Reflect.construct(C,args,C);
        assert.equal(Object.getPrototypeOf(result),C.prototype,path);
        assert.equal(result.buffer,s.buffer,path);
        assert.ok(!seen.has(result),path);
        seen.add(result);
        s.views[event.id] = result;
        return result;
      }
    });
  }
  wrap(ctx.ArrayBuffer.prototype,"resize",(fn,self,args) => {
    const event = next("resize");
    assert.equal(self,s.buffer,path);
    assert.deepEqual(Array.from(args),[event.after.length*s.width],path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    image(event.after);
    return result;
  });
  wrap(ctx,"MayNeedBigInt",(fn,self,args) => {
    const event = next("convert");
    assert.equal(args.length,2,path);
    assert.equal(args[0],s.views[4],path);
    assert.equal(args[1],event.n,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,event.x,path);
    return result;
  });
  wrap(ctx,"ToNumbers",(fn,self,args) => {
    const event = next("numbers");
    assert.equal(args.length,1,path);
    assert.equal(args[0],s.views[event.id],path);
    const result = Reflect.apply(fn,self,args);
    assert.deepEqual(Array.from(result),event.data,path);
    s.read = result;
    return result;
  });
  wrap(ctx.assert,"compareArray",(fn,self,args) => {
    const event = next("assert");
    assert.equal(args.length,2,path);
    assert.equal(args[0],s.read,path);
    assert.deepEqual(Array.from(args[0]),event.data,path);
    assert.deepEqual(Array.from(args[1]),event.data,path);
    s.read = undefined;
    return Reflect.apply(fn,self,args);
  });
  wrap(ctx.assert,"throws",(fn,self,args) => {
    next("catch");
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(active,false,path);
    active = true;
    const prior = caught;
    const result = Reflect.apply(fn,self,args);
    active = false;
    assert.equal(caught,prior+1,path);
    return result;
  });
  wrap(borrowed ? ctx.Array.prototype : Object.getPrototypeOf(ctx.Int8Array.prototype),"sort",(fn,self,args) => {
    const event = next("call");
    assert.equal(self,s.views[event.kind],path);
    assert.equal(self.buffer,s.buffer,path);
    assert.equal(self.length,event.length,path);
    assert.equal(self.byteOffset,event.bad ? 0 : event.start*s.width,path);
    assert.equal(active,!borrowed && event.bad,path);
    assert.equal(args.length,Number(custom),path);
    let entered = true;
    if (custom) {
      assert.equal(typeof args[0],"function",path);
      assert.equal(args[0].name,"OddBeforeEvenComparison",path);
      if (s.callback) assert.equal(args[0],s.callback,path);
      s.callback = args[0];
      args[0] = new Proxy(s.callback,{apply(cmp,receiver,pair) {
        assert.ok(entered && !event.bad,path);
        assert.equal(receiver,undefined,path);
        assert.equal(pair.length,2,path);
        for (const v of pair) assert.ok(event.slice.some(item => Object.is(item,v)),path);
        const answer = Reflect.apply(cmp,receiver,pair);
        assert.equal(answer,order(true,...pair),path);
        return answer;
      }});
    }
    let result;
    try {
      result = Reflect.apply(fn,self,args);
    } catch (err) {
      assert.ok(!borrowed && event.bad,path);
      assert.equal(Object.getPrototypeOf(err),ctx.TypeError.prototype,path);
      ++caught;
      image(event.after);
      throw err;
    } finally {
      entered = false;
    }
    assert.ok(borrowed || !event.bad,path);
    assert.equal(result,self,path);
    image(event.after);
    return result;
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(active,false,path);
    assert.equal(index+1,roster.length,path);
    assert.equal(pc,programs[index].length,path);
    assert.equal(caught,borrowed ? 0 : 8*roster.length,path);
    assert.equal(s.read,undefined,path);
  };
}
