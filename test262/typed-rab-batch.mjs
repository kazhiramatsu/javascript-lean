import assert from "node:assert/strict";
import { Script } from "node:vm";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";
import { sha256 } from "./inventory.mjs";
import { checkImage, parameters, edit } from "./resize-edit.mjs";

const file = /^test\/built-ins\/TypedArray\/prototype\/(copyWithin|fill|reverse)\/resizable-buffer\.js$/;

export function typedRABBatchProfile(path) {
  if (file.test(path)) return "typedRABBatch";
}

export function typedRABBatchMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABBatchProfile(path),path);
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
}

export function typedRABBatchPlan(row,source,harness,profile) {
  typedRABBatchMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  verifyResizeHelpers(row,harness);
  const method = file.exec(row.path)[1];
  return ctx => observe(ctx,row.path,method,constructors(ctx,row.path));
}

// Compute a separate trace before calling the guest. Preserve every
// intermediate image, including the unchanged one after each TypeError.
function schedule(C,method) {
  const width = C.BYTES_PER_ELEMENT;
  const scalar = C.name.includes("Big") ? BigInt : Number;
  const fill = method === "fill", copy = method === "copyWithin";
  const sizes = fill ? [4,3,1,6,6] : [4,3,1,0,6];
  const events = [];
  let values = Array(4).fill(scalar(0));
  const push = (op,extra={}) => events.push({op,values,...extra});
  push("create");
  push("new",{id:0,tail:[0,4]});
  push("new",{id:1,tail:[2*width,2]});
  push("new",{id:2,tail:[0]});
  push("new",{id:3,tail:[2*width]});
  if (!fill) push("new",{id:4,tail:[]});

  function compare(id) {
    const start = (id % 2) * 2;
    const data = id < 2 ? values.slice(start,4) : values.slice(start);
    if (fill) push("new",{id:5,tail:[0,values.length]});
    else push("numbers",{id,data:data.map(Number)});
    push("assert",{data:data.map(Number)});
  }
  if (fill) compare(4);
  for (let step = 0; step < 20; ++step) {
    const size = sizes[Math.floor(step/4)];
    const kind = size <= 1 ? [0,1,3,2][step%4] : step%4;
    if (values.length !== size) {
      const after = Array.from({length:size},(_,i) => values[i] ?? scalar(0));
      push("resize",{after});
      values = after;
    }
    if (!fill && (kind === 0 || (copy && (size === 6 || (size === 4 && kind < 3))))) {
      for (let i = 0; i < size; ++i) {
        const n = copy ? i : 2*i;
        push("convert",{n,x:scalar(n)});
        values = values.slice();
        values[i] = scalar(n);
      }
    }
    if ((copy || fill) && kind === 2 && size < 4) compare(copy ? 2 : 4);
    const offset = 2*(kind%2);
    const bad = size < (kind < 2 ? 4 : offset);
    const length = bad ? 0 : (kind < 2 ? 4 : size)-offset;
    const args = parameters(method,step,kind,size,scalar);
    const after = bad ? values : edit(values,method,offset,length,args);
    if (bad) push("catch");
    push("call",{kind,bad,length,offset:bad ? 0 : offset*width,args,after});
    values = after;
    if (!bad) compare(copy ? kind : 4);
  }
  return events;
}

// The first run uses unmodified harness and constructors. This second
// realm preserves targets and receivers and checks live bytes throughout.
function observe(ctx,path,method,roster) {
  const entries = new Script("ctors",{filename:"typed-rab-batch.js"})
    .runInContext(ctx,{timeout:1000});
  const programs = roster.map(C => schedule(C,method));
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
    if (method !== "fill") assert.equal(args[0],s.read,path);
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
  wrap(Object.getPrototypeOf(ctx.Int8Array.prototype),method,(fn,self,args) => {
    const event = next("call");
    assert.equal(self,s.views[event.kind],path);
    assert.equal(self.buffer,s.buffer,path);
    assert.equal(self.length,event.length,path);
    assert.equal(self.byteOffset,event.offset,path);
    assert.equal(active,event.bad,path);
    assert.deepEqual(Array.from(args),event.args,path);
    let result;
    try {
      result = Reflect.apply(fn,self,args);
    } catch (err) {
      assert.ok(event.bad,path);
      assert.equal(Object.getPrototypeOf(err),ctx.TypeError.prototype,path);
      ++caught;
      image(event.after);
      throw err;
    }
    assert.ok(!event.bad,path);
    assert.equal(result,self,path);
    image(event.after);
    return result;
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(active,false,path);
    assert.equal(index+1,roster.length,path);
    assert.equal(pc,programs[index].length,path);
    assert.equal(caught,(method === "fill" ? 5 : 8)*roster.length,path);
  };
}
