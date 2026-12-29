import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";

const profileName = "arrayViewConcat";
const cases = new Map([
  ["test/built-ins/Array/prototype/concat/Array.prototype.concat_large-typed-array.js", {profile:profileName,sha256:"6b01d53b467f224a25c8c1a0a95c13627f4261ac5592dafb2d838235bef92eec",n:4000,feature:false}],
  ["test/built-ins/Array/prototype/concat/Array.prototype.concat_small-typed-array.js", {profile:profileName,sha256:"c564955350118c490da1e221eaf76200306f157dc5817c4afde810b40fec219a",n:1,feature:true}],
]);
const helpers = new Map([...scripts,
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);
const profiles = new Map([[profileName,{
  modes:["sloppy","strict"],flags:[],includes:["compareArray.js"],scriptTimeoutMs:2000,
}]]);
const {verifyEval, requireSource, trace} = pinned(cases, profiles, helpers);

export function validateArrayViewConcat(row, profile) {
  const item = cases.get(row.path);
  assert.ok(item, row.path);
  assert.equal(profile, item.profile, row.path);
  assert.equal(row.sha256, item.sha256, row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["Symbol.isConcatSpreadable"],
      ["compareArray.js"],Array.from(helpers.keys())],row.path);
}

const names = ["Uint8Array","Uint16Array","Uint32Array","Float32Array","Float64Array"];
const exponents = [8,16,32];
const bounds = [256,65536,4294967296];

// This also runs on the untouched realm. The global var retains all
// three actual Math.pow results. A different approximation is allowed
// whenever the remainder survives the unsigned element store exactly.
function captured(ctx, path, count, n) {
  assert.equal(ctx.max.length,count,path);
  return Array.from(ctx.max,(v,i) => {
    if (i >= 3) {
      assert.equal(v,false,path);
      return undefined;
    }
    assert.equal(typeof v,"number",path);
    const r = n % v;
    assert.ok(Number.isInteger(r) && r >= 0 && !Object.is(r,-0) && r < bounds[i],path);
    return r;
  });
}

function plan(ctx,path,{feature,n},instrument) {
  const roster = feature && typeof ctx.Float16Array !== "undefined"
    ? [...names,"Float16Array"] : names;
  const widths = roster.map(name=>ctx[name]);
  for (const ctor of widths) assert.equal(typeof ctor,"function",path);
  const length = Object.getOwnPropertyDescriptor(
    Object.getPrototypeOf(ctx.Uint8Array.prototype),"length").get;
  const powers = [];
  const buffers = new Set();
  const seen = new Set();
  let index = 0;
  let paired, previousItems, waiting;
  if (instrument) {
    ctx.Math.pow = new Proxy(ctx.Math.pow,{apply(fn,self,args) {
      assert.equal(self,ctx.Math,path);
      assert.ok(powers.length < exponents.length,path);
      assert.deepEqual(Array.from(args),[2,exponents[powers.length]],path);
      const v = Reflect.apply(fn,self,args);
      powers.push(v);
      return v;
    }});
    ctx.Array.prototype.concat = new Proxy(ctx.Array.prototype.concat,{apply(fn,self,args) {
      assert.equal(powers.length,3,path);
      assert.equal(waiting,undefined,path);
      const i = Math.floor(index/5), phase = index%5;
      const whole = phase === 0 || phase === 2;
      assert.ok(i < widths.length && Array.isArray(self) && self.length === 0,path);
      assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
      assert.equal(args.length,whole ? 2 : 1,path);
      const a = args[0];
      assert.equal(Object.getPrototypeOf(a),widths[i].prototype,path);
      assert.equal(Reflect.apply(length,a,[]), phase === 4 ? 1 : n,path);
      const flag = Object.getOwnPropertyDescriptor(a,Symbol.isConcatSpreadable);
      if (whole) {
        assert.equal(flag,undefined,path);
        assert.equal(args[1],a,path);
        paired = a;
      } else {
        assert.deepEqual(flag,{value:true,writable:true,enumerable:true,configurable:true},path);
        if (phase !== 4) assert.equal(a,paired,path);
      }
      if (whole || phase === 4) {
        assert.ok(!seen.has(a) && !buffers.has(a.buffer),path);
        seen.add(a);
        buffers.add(a.buffer);
      }
      const ownLength = Object.getOwnPropertyDescriptor(a,"length");
      if (phase === 4) {
        assert.deepEqual(ownLength,
          {value:4000,writable:false,enumerable:false,configurable:false},path);
      } else assert.equal(ownLength,undefined,path);
      const result = Reflect.apply(fn,self,args);
      assert.ok(Array.isArray(result) && result !== self,path);
      assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
      waiting = {result,a,phase,whole,i};
      return result;
    }});
    ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{apply(fn,self,args) {
      assert.ok(waiting,path);
      assert.equal(args.length,2,path);
      const {result,a,phase,whole,i} = waiting;
      const expected = args[1];
      assert.equal(args[0],result,path);
      assert.ok(Array.isArray(expected) && expected !== result,path);
      const size = whole ? 2 : phase === 4 ? 4000 : n;
      assert.equal(expected.length,size,path);
      assert.equal(result.length,size,path);
      if (phase === 1) previousItems = expected;
      if (phase === 3) assert.equal(expected,previousItems,path);
      const r = captured(ctx,path,widths.length,n)[i];
      for (let j=0;j<size;j++) {
        const present = phase !== 4 || j === 0;
        assert.equal(Object.hasOwn(result,j),present,path);
        assert.equal(Object.hasOwn(expected,j),present,path);
        const x = whole ? a : phase === 4 ? (j ? undefined : 0) : (i < 3 ? r : j);
        assert.equal(result[j],x,path);
        assert.equal(expected[j],x,path);
        if (!whole) assert.equal(a[j],x,path);
      }
      const value = Reflect.apply(fn,self,args);
      index++;
      waiting = undefined;
      return value;
    }});
  }
  return result => {
    assert.equal(result,undefined,path);
    captured(ctx,path,widths.length,n);
    if (feature) assert.deepEqual(Array.from(ctx.TAs),widths,path);
    if (instrument) {
      assert.equal(waiting,undefined,path);
      assert.equal(index,widths.length*5,path);
      assert.equal(buffers.size,widths.length*3,path);
      assert.deepEqual(Array.from(ctx.max).slice(0,3),powers,path);
    }
  };
}

export function observeArrayViewConcat({row,profile,source},harness) {
  validateArrayViewConcat(row,profile);
  assert.equal(verifyEval(row,profile,harness),false,row.path);
  const item = cases.get(row.path);
  requireSource(row,item,source);
  for (const mode of row.modes) {
    trace(row,mode,item,source,ctx=>plan(ctx,row.path,item,false));
    trace(row,mode,item,source,ctx=>plan(ctx,row.path,item,true));
  }
  return row.modes.length;
}
