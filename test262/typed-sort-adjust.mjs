import assert from "node:assert/strict";
import { Script } from "node:vm";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";
import { sha256 } from "./inventory.mjs";
import { checkImage } from "./resize-edit.mjs";

import { scriptContext } from "./realm.mjs";

const direct = new Map([
  ["test/built-ins/TypedArray/prototype/sort/comparefn-grow.js",
    {count:6,digest:"e0bf17b4e7628a707bbd384e1c895f2db4a573b383a1ab067ca96138fba099ba"}],
  ["test/built-ins/TypedArray/prototype/sort/comparefn-shrink.js",
    {count:2,digest:"3983dfd1bc19bbc4c93a7096471ac66f0d1497192cb44c75590c120717768bec"}],
]);

const borrowed = new Map([
  ["test/built-ins/Array/prototype/sort/comparefn-grow.js",
    {count:6,digest:"06183c9ca90dd8665596a161621dd0cc65e03d0b17b246aa63d6221a9c31ac41"}],
  ["test/built-ins/Array/prototype/sort/comparefn-shrink.js",
    {count:2,digest:"55d3efbcbe0c5a6c3e419086d77d49177f85ca0d50cfc1e103d93c46f9b422a6"}],
]);

export const typedSortAdjustPaths = Array.from(direct.keys());
export const arraySortAdjustPaths = Array.from(borrowed.keys());
export function arraySortAdjustProfile(path) {
  if (borrowed.has(path)) return "arraySortAdjust";
}
export function typedSortAdjustProfile(path) {
  if (direct.has(path)) return "typedSortAdjust";
}
export function validateTypedSortAdjust(row,profile) {
  assert.equal(profile,"typedSortAdjust",row.path);
  assert.equal(profile,typedSortAdjustProfile(row.path),row.path);
  validate(row,direct);
}
export function validateArraySortAdjust(row,profile) {
  assert.equal(profile,"arraySortAdjust",row.path);
  assert.equal(profile,arraySortAdjustProfile(row.path),row.path);
  validate(row,borrowed);
}
function validate(row,files) {
  const {path} = row;
  const {digest,count} = files.get(path);
  assert.equal(row.sha256,digest,path);
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  const features = count === 6 ? ["resizable-arraybuffer"] :
    ["resizable-arraybuffer","Array.prototype.includes"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],features,includes,["assert.js","sta.js",...includes]],path);
}

function observe(ctx,path,count,ordinary) {
  const roster = constructors(ctx,path);
  const entries = new Script("ctors").runInContext(ctx,{timeout:1000});
  const old = [10,9,8,7];
  const transferred = count === 2 ? [10,9] : [...old,0,0];
  const seen = new Set();
  let step = 0, s;
  const image = values => checkImage(path,s.C,s.buffer,values.map(s.scalar));
  function hook(base,key,apply) {
    base[key] = new Proxy(base[key],{apply});
  }
  function completed() {
    assert.equal(s.phase,"done",path);
    assert.equal(s.views.length,2,path);
    assert.equal(s.conversions,4,path);
    assert.equal(s.calls,s.changes,path);
    assert.ok(s.calls > 0,path);
    image(s.result);
  }
  hook(ctx,"CreateResizableArrayBuffer",(fn,self,args) => {
    if (s) completed();
    assert.ok(step < 2*roster.length,path);
    const i = step % roster.length;
    const C = roster[i], width = C.BYTES_PER_ELEMENT;
    assert.deepEqual(Array.from(args),[4*width,8*width],path);
    const buffer = Reflect.apply(fn,self,args);
    assert.equal(buffer.resizable,true,path);
    assert.equal(buffer.maxByteLength,8*width,path);
    assert.ok(!seen.has(buffer),path);
    seen.add(buffer);
    const scalar = C.name.includes("Big") ? BigInt : Number;
    s = {i,C,width,buffer,scalar,tracking:step++ >= roster.length,
      phase:"new",views:[],conversions:0,calls:0,changes:0};
    image([0,0,0,0]);
    return buffer;
  });
  for (const [i,C] of roster.entries()) {
    entries[i] = new Proxy(C,{
      construct(target,args,newTarget) {
        assert.equal(s.phase,"new",path);
        assert.equal(s.i,i,path);
        assert.equal(target,s.C,path);
        assert.equal(newTarget,entries[i],path);
        const fixed = !s.tracking && !s.views.length;
        assert.equal(args[0],s.buffer,path);
        assert.deepEqual(Array.from(args).slice(1),fixed ? [0,4] : [0],path);
        const view = Reflect.construct(C,args,C);
        assert.equal(Object.getPrototypeOf(view),C.prototype,path);
        assert.equal(view.buffer,s.buffer,path);
        assert.equal(view.length,4,path);
        assert.ok(!seen.has(view),path);
        seen.add(view);
        s.views.push(view);
        if (s.views.length === 2) s.phase = "populate";
        return view;
      }
    });
  }
  hook(ctx,"MayNeedBigInt",(fn,self,args) => {
    assert.equal(s.phase,"populate",path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],s.views[1],path);
    assert.equal(args[1],old[s.conversions],path);
    image(old.map((n,i) => i < s.conversions ? n : 0));
    s.phase = "hook";
    const result = Reflect.apply(fn,self,args);
    assert.equal(s.phase,"hookChecked",path);
    assert.equal(result,s.scalar(old[s.conversions]),path);
    s.phase = ++s.conversions === 4 ? "sort" : "populate";
    return result;
  });
  hook(ctx.ArrayBuffer.prototype,"resize",(fn,self,args) => {
    assert.equal(s.phase,"callback",path);
    assert.equal(self,s.buffer,path);
    assert.deepEqual(Array.from(args),[count*s.width],path);
    image(s.changes ? transferred : old);
    const out = Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    image(transferred);
    assert.equal(++s.changes,s.calls,path);
    assert.equal(s.views[1].length,count,path);
    assert.equal(s.views[0].length,s.tracking ? count : count === 2 ? 0 : 4,path);
    s.phase = "resized";
    return out;
  });
  hook(ordinary ? ctx.Array.prototype : Object.getPrototypeOf(ctx.Int8Array.prototype),"sort",(fn,self,args) => {
    assert.equal(s.phase,"sort",path);
    assert.equal(args.length,1,path);
    assert.equal(self,s.views[0],path);
    assert.equal(self.length,4,path);
    assert.equal(self.buffer,s.buffer,path);
    image(old);
    assert.equal(typeof args[0],"function",path);
    assert.ok(!seen.has(args[0]),path);
    seen.add(args[0]);
    s.phase = "sorting";
    args[0] = new Proxy(args[0],{apply(cmp,receiver,pair) {
      assert.equal(s.phase,"sorting",path);
      assert.equal(receiver,undefined,path);
      assert.equal(pair.length,2,path);
      for (const v of pair) assert.ok(old.map(s.scalar).includes(v),path);
      ++s.calls;
      s.phase = "callback";
      const result = Reflect.apply(cmp,receiver,pair);
      assert.equal(s.phase,"resized",path);
      assert.equal(result,Math.sign(Number(pair[0])-Number(pair[1])),path);
      s.phase = "sorting";
      return result;
    }});
    const out = Reflect.apply(fn,self,args);
    assert.equal(s.phase,"sorting",path);
    assert.equal(out,self,path);
    assert.ok(s.calls > 0,path);
    assert.equal(self.buffer,s.buffer,path);
    if (count === 6) s.result = [7,8,9,10,0,0];
    else if (!s.tracking) s.result = [10,9];
    else {
      // Exactly the prefix visible after the two later puts are skipped.
      // The hidden suffix is not observed and no order is assumed here.
      s.result = Array.from(s.views[1],Number);
      assert.equal(s.result.length,2,path);
      assert.equal(new Set(s.result).size,2,path);
      for (const x of s.result) assert.ok(old.includes(x),path);
    }
    image(s.result);
    s.phase = "numbers";
    return out;
  });
  hook(ctx,"ToNumbers",(fn,self,args) => {
    assert.equal(s.phase,"numbers",path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],s.views[1],path);
    const out = Reflect.apply(fn,self,args);
    assert.deepEqual(Array.from(out),s.result,path);
    s.array = out;
    s.phase = count === 2 && s.tracking ? "length" : "compare";
    return out;
  });
  hook(ctx.assert,"compareArray",(fn,self,args) => {
    assert.equal(s.phase,"compare",path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],s.array,path);
    assert.deepEqual(Array.from(args[1]),s.result,path);
    s.phase = "done";
    return Reflect.apply(fn,self,args);
  });
  hook(ctx.assert,"sameValue",(fn,self,args) => {
    if (s.phase === "hook") {
      assert.deepEqual(Array.from(args),["number","number"],path);
      s.phase = "hookChecked";
    } else {
      assert.equal(s.phase,"length",path);
      assert.deepEqual(Array.from(args),[2,2],path);
      s.phase = "includes";
      s.slot = 0;
    }
    return Reflect.apply(fn,self,args);
  });
  hook(ctx.Array.prototype,"includes",(fn,self,args) => {
    assert.equal(s.phase,"includes",path);
    assert.deepEqual(Array.from(self),old,path);
    assert.deepEqual(Array.from(args),[s.result[s.slot]],path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,true,path);
    s.phase = "member";
    return result;
  });
  hook(ctx,"assert",(fn,self,args) => {
    assert.equal(s.phase,"member",path);
    assert.deepEqual(Array.from(args),[true],path);
    s.phase = ++s.slot === 2 ? "done" : "includes";
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(step,2*roster.length,path);
    completed();
  };
}

function fresh(row,harness) {
  const ctx = scriptContext();
  for (const name of row.harness)
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  return ctx;
}

export function observeTypedSortAdjust(item,harness) {
  validateTypedSortAdjust(item.row,item.profile);
  return inspect(item,harness,direct);
}

export function observeArraySortAdjust(item,harness) {
  validateArraySortAdjust(item.row,item.profile);
  return inspect(item,harness,borrowed);
}

function inspect({row,source},harness,files) {
  assert.equal(sha256(source),row.sha256,row.path);
  verifyResizeHelpers(row,harness);
  for (const mode of row.modes) {
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(raw,{filename:row.path});
    const run = ctx => script.runInContext(ctx,{timeout:1000});
    assert.equal(run(fresh(row,harness)),undefined,row.path);
    const ctx = fresh(row,harness);
    const check = observe(ctx,row.path,files.get(row.path).count,files === borrowed);
    check(run(ctx));
  }
  return row.modes.length;
}
