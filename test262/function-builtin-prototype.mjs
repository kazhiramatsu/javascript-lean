import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const profile = "functionBuiltinPrototype";
const cases = new Map([
  ["test/staging/sm/Function/builtin-no-prototype.js", Object.freeze({
    profile, sha256: "4b968bafac54d5bf63163728acef23bae04c2fbc59a2f670ecac89ad186e1330"
  })]
]);

export function nativeGate(cases, profile) {
  const helper = ["nativeErrors.js","601b5841cc3df18b72c3b5ce35c4d737acb3843c733b786991461ec5a6184508"];
  const modes = ["sloppy","strict"];
  return pinned(cases,new Map([[profile,{flags:[],modes,includes:[helper[0]]}]]),
    new Map([...scripts,helper]));
}

const gate = nativeGate(cases,profile);

export function verifyEval(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  return gate.verifyEval(row,name,harness);
}

export function nativeTargets(ctx,path) {
  const native = [ctx.Error,ctx.EvalError,ctx.RangeError,ctx.ReferenceError,
    ctx.SyntaxError,ctx.TypeError,ctx.URIError];
  assert.deepEqual(Array.from(ctx.nativeErrors),native,path);
  const ctors = [ctx.Object,ctx.Function,ctx.Array,ctx.String,ctx.Boolean,
    ctx.Number,ctx.Date,ctx.RegExp,...native];
  const funcs = [ctx.eval,ctx.isFinite,ctx.isNaN,ctx.parseFloat,ctx.parseInt,
    ctx.decodeURI,ctx.decodeURIComponent,ctx.encodeURI,ctx.encodeURIComponent];
  return { ctors, funcs };
}

const constants = ["E","LN10","LN2","LOG10E","LOG2E","PI","SQRT1_2","SQRT2"];
const unary = [
  "abs","acos","acosh","asin","asinh","atan","atanh","cbrt","ceil","clz32",
  "cos","cosh","exp","expm1","f16round","floor","fround","log","log1p","log10",
  "log2","round","sign","sin","sinh","sqrt","tan","tanh","trunc"
];
const binary = ["atan2","hypot","imul","max","min","pow"];

export function mathInventory(ctx,path) {
  const names = Array.from(ctx.Object.getOwnPropertyNames(ctx.Math));
  const methods = [["random",0],...unary.map(x => [x,1]),...binary.map(x => [x,2])];
  if (names.includes("sumPrecise")) methods.push(["sumPrecise",1]);
  assert.deepEqual(names.toSorted(),[...constants,...methods.map(([key]) => key)].sort(),path);
  for (const name of constants) {
    const d = Object.getOwnPropertyDescriptor(ctx.Math,name);
    assert.equal(typeof d.value,"number",path);
    assert.equal(d.value,Math[name],path);
  }
  for (const [name,n] of methods) {
    const d = Object.getOwnPropertyDescriptor(ctx.Math,name);
    assert.equal(typeof d.value,"function",path);
    assert.equal(d.value.name,name,path);
    assert.equal(d.value.length,n,path);
    assert.equal("prototype" in d.value,false,path);
  }
  return { names, count: methods.length };
}

export const functionBuiltinPrototype = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  const {path} = row;
  const {ctors,funcs} = nativeTargets(ctx,path);
  const {names,count} = mathInventory(ctx,path);
  const missing = [undefined,undefined];
  const own = [false,false];
  const expected = [missing,own,missing];
  for (const c of ctors) {
    const type = c === ctx.Function ? "function" : "object";
    expected.push([type,type],[c,c]);
  }
  for (const f of funcs) {
    assert.equal("prototype" in f,false,path);
    expected.push(own,missing);
  }
  for (let i=0;i<count;i++) expected.push(missing);
  expected.push([0,0,"don't crash"]);
  assert.equal(expected.length,52+count,path);
  const finish = sameChecks(ctx,path,expected);
  return result => {
    assert.equal(result,undefined,path);
    finish();
    assert.deepEqual(Array.from(ctx.builtin_ctors),ctors,path);
    assert.deepEqual(Array.from(ctx.builtin_funcs),funcs,path);
    assert.deepEqual(Array.from(ctx.names),names,path);
    assert.equal(ctx.c,ctx.URIError,path);
    assert.equal(ctx.i,names.length,path);
    assert.equal(ctx.m,ctx.Math[names.at(-1)],path);
  };
});
