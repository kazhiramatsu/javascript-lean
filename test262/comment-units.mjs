import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";
import { pinned, scripts, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/comments/S7.4_A5.js",{"sha256":"750e81132560c5ab7915bfca83e7afea4d458455ea476fc20873e37debfa8ec1","kind":"line","probes":65536,"profile":"commentUnits","dynamic":true}],
  ["test/language/comments/S7.4_A6.js",{"sha256":"8d89c2b5ebb2410a9f0d06b30b31f72b727a8e079080ee4457c5bdf33e4966a6","kind":"block","probes":65536,"profile":"commentUnitsHex","dynamic":true}],
]);

const normal = select(cases,"commentUnits");
const helper = select(cases,"commentUnitsHex");
const options = {flags:[],modes:["sloppy","strict"],scriptTimeoutMs:5000};
const extra = "decimalToHexString.js";
const gate = pinned(normal,new Map([["commentUnits",options]]));
const withHex = pinned(helper,new Map([
  ["commentUnitsHex",{...options,includes:[extra]}],
]),new Map([...scripts,[extra,"bc8786436987220b53cbc28443697f1fb61d5818fbf4f0741fd80a736d1d4ff5"]]));

export function permitsEval(row,profile) {
  return gate.permitsEval(row,profile) || withHex.permitsEval(row,profile);
}
export function verifyEval(row,profile,harness) {
  return gate.verifyEval(row,profile,harness) || withHex.verifyEval(row,profile,harness);
}
export function requireSource(row,spec,source) {
  assert.equal(cases.get(row.path),spec,row.path);
  const policy = spec.profile === "commentUnitsHex" ? withHex : gate;
  policy.requireSource(row,spec,source);
}

const digits = "0123456789ABCDEF";
const separator = n => n===10 || n===13 || n===0x2028 || n===0x2029;
const hex = n => digits[n>>12]+digits[(n>>8)&15]+digits[(n>>4)&15]+digits[n&15];

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const { path } = row;
  const line = spec.kind==="line";
  const initial = new Set(Reflect.ownKeys(ctx));
  const ctor = ctx.String;
  const originalEval = ctx.eval;
  const noError = noFailure(ctx,path);
  let next = 0;
  const hits = [];
  const failed = n => assert.fail(path+" at code unit "+n);
  function previous(n) {
    if (!line) {
      if (ctx.differs!==false) failed(n);
      return;
    }
    if (ctx.xx!==String.fromCharCode(n) || ctx.LineTerminators!==separator(n) ||
        !Object.is(ctx.yy,separator(n) ? -1 : 0)) failed(n);
    if (ctx.yy===-1) hits.push(n);
  }
  // Observe the prior pass before the next fromCharCode result replaces xx.
  // Changing eval to a proxy would turn the original calls into indirect eval.
  const watched = new Proxy(ctor.fromCharCode,{
    apply(target,self,args) {
      const i = next++;
      if (i>=65536 || self!==ctor || args.length!==1) failed(i);
      if (i>0) previous(i-1);
      if (line) {
        const s = hex(i);
        if (ctx.uu!==s || args[0]!=="0x"+s ||
            ctx.i1!==(i>>12) || ctx.i2!==((i>>8)&15) ||
            ctx.i3!==((i>>4)&15) || ctx.i4!==(i&15)) failed(i);
      } else if (ctx.indexI!==i || args[0]!==i || !Object.is(ctx.xx,0)) failed(i);
      const value = Reflect.apply(target,self,args);
      if (typeof value!=="string" || value.length!==1 || value.charCodeAt(0)!==i) failed(i);
      return value;
    },
  });
  ctor.fromCharCode = watched;
  return result => {
    assert.equal(result,undefined,path);
    noError();
    assert.equal(next,spec.probes,path);
    assert.equal(next,65536,path);
    assert.equal(ctx.eval,originalEval,path);
    assert.equal(ctor.fromCharCode,watched,path);
    previous(65535);
    assert.deepEqual(hits,line ? [10,13,8232,8233] : [],path);
    const expected = new Map();
    if (line) {
      const array = ctx.hex;
      assert.equal(Object.getPrototypeOf(array),ctx.Array.prototype,path);
      assert.equal(array.length,16,path);
      for (let i=0;i<16;i++) assert.equal(array[i],digits[i],path);
      expected.set("hex",array);
      for (let i=1;i<=4;i++) expected.set("i"+i,16);
      expected.set("xx","\uFFFF");
      expected.set("uu","FFFF");
      expected.set("yy",0);
      expected.set("LineTerminators",false);
    } else {
      expected.set("indexI",65536);
      expected.set("xx",0);
      expected.set("differs",false);
    }
    const added = Reflect.ownKeys(ctx).filter(k=>!initial.has(k));
    assert.deepEqual(added.sort(),[...expected.keys()].sort(),path);
    bindings(ctx,path,[...expected.keys()],expected);
  };
}

export const commentUnits = makeObserver(normal,monitor);
export const commentUnitsHex = makeObserver(helper,monitor);
