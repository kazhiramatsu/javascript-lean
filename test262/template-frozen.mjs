import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

import { frozenTemplate } from "./template-object.mjs";
import { pinned, scripts, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/tagged-template/template-object-frozen-non-strict.js",{"sha256":"faf8a183da1693cee32533b5a853d55ec8ce271b5b6a2eed4654e138c7372dd9","kind":"ignored","probes":4,"profile":"templateFrozenSloppy"}],
  ["test/language/expressions/tagged-template/template-object-frozen-strict.js",{"sha256":"652b465a4c89720a9b585cdb1edf6f27a366fc69178ae2379ff03b487886ba87","kind":"throws","probes":4,"profile":"templateFrozenStrict"}],
  ["test/language/expressions/tagged-template/template-object.js",{"sha256":"dc6c7260e0384abdf9e7cb2866998f1467bf03dc0bf49f2b626fef58cc33c972","kind":"descriptors","probes":7,"profile":"templateFrozen"}],
]);


const properties = pinned(cases,new Map([
  ["templateFrozen",{flags:[],modes:["sloppy","strict"],includes:["propertyHelper.js"]}]
]),new Map([...scripts,["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"]]));
const simple = pinned(cases,new Map([
  ["templateFrozenSloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["templateFrozenStrict",{flags:["onlyStrict"],modes:["strict"]}]
]));

// This is an authentication hook only. No profile enables compilation.
export function verifyEval(row,profile,harness) {
  properties.verifyEval(row,profile,harness);
  simple.verifyEval(row,profile,harness);
  return false;
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  const checks = spec.kind === "descriptors";
  (checks ? properties : simple).requireSource(row,spec,source);
  const root = ctx.Object.prototype;
  const proto = ctx.Array.prototype;
  const typeError = ctx.TypeError;
  const clean = noFailure(ctx,path);
  const log = [];
  const failures = new Set();
  let inside = false;
  let current;
  function snapshot() {
    if (!current) current = ctx.templateObject;
    assert.equal(ctx.templateObject,current,path);
    const raw = frozenTemplate(path,proto,current,checks ? ["",""] : [""]);
    for (const array of [current,raw]) assert.equal("test262Prop" in array,false,path);
    return raw;
  }
  const words = [
    'The template object is frozen',
    'The "raw" object is frozen'
  ];
  const tests = checks ? ["array","raw","array","0","length","0","length"] :
    mode === "strict" ? ["present","throws","raw","throws"] : ["present","same","same","raw"];
  function visit(kind,args) {
    const n = log.length;
    assert.equal(kind,tests[n],path);
    log.push(kind);
    const raw = snapshot();
    let expected;
    if (kind === "array") {
      expected = [true,n === 0 ? "The template object is an array" : 'The "raw" object is an array'];
    } else if (kind === "present") expected = [true];
    else if (kind === "raw" && !checks) {
      expected = [true,'Template object defines a `raw` property'];
    } else if (kind === "same") expected = [undefined,undefined,words[n-1]];
    else if (kind === "throws") {
      assert.equal(args.length,2,path);
      assert.equal(args[0],typeError,path);
      assert.equal(typeof args[1],"function",path);
      return;
    } else {
      const holder = n >= 5 ? raw : current;
      assert.equal(args.length,3,path);
      const [object,key,attrs] = args;
      assert.equal(object,holder,path);
      assert.equal(key,kind,path);
      assert.equal(Object.getPrototypeOf(attrs),root,path);
      assert.deepEqual(Reflect.ownKeys(attrs),["enumerable","writable","configurable"],path);
      expectData(path,attrs,"enumerable",key==="0",true,true,true);
      expectData(path,attrs,"writable",false,true,true,true);
      expectData(path,attrs,"configurable",false,true,true,true);
      return;
    }
    assert.equal(args.length,expected.length,path);
    expected.forEach((x,i)=>assert.equal(args[i],x,path));
  }
  if (checks) {
    ctx.verifyProperty = new Proxy(ctx.verifyProperty,{apply(fn,self,args) {
      visit(args[1],args);
      inside = true;
      try {
        const out = Reflect.apply(fn,self,args);
        assert.equal(out,true,path);
        snapshot();
        return out;
      } finally { inside = false; }
    }});
  } else if (mode === "strict") {
    ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
      visit("throws",args);
      let invoked = 0;
      const thunk = new Proxy(args[1],{apply(callback,receiver,actual) {
        assert.equal(++invoked,1,path);
        assert.equal(actual.length,0,path);
        try { return Reflect.apply(callback,receiver,actual); }
        catch (error) {
          assert.equal(Object.getPrototypeOf(error),typeError.prototype,path);
          failures.add(error);
          throw error;
        }
      }});
      const out = Reflect.apply(fn,self,[args[0],thunk]);
      assert.equal(invoked,1,path);
      snapshot();
      return out;
    }});
  } else {
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
      visit("same",args);
      return Reflect.apply(fn,self,args);
    }});
  }
  ctx.assert = new Proxy(ctx.assert,{apply(fn,self,args) {
    if (!inside) visit(checks ? "array" : log.length === 0 ? "present" : "raw",args);
    return Reflect.apply(fn,self,args);
  }});
  return result => {
    assert.equal(result,checks ? true : undefined,path);
    assert.equal(log.length,spec.probes,path);
    assert.deepEqual(log,tests,path);
    assert.equal(failures.size,spec.kind === "throws" ? 2 : 0,path);
    clean();
    snapshot();
    expectData(path,ctx,"templateObject",current,true,true,false);
    if (!checks) expectData(path,ctx,"threwError",false,true,true,false);
  };
}
export const templateFrozen = makeObserver(select(cases,"templateFrozen"),monitor);
export const templateFrozenSloppy = makeObserver(select(cases,"templateFrozenSloppy"),monitor);
export const templateFrozenStrict = makeObserver(select(cases,"templateFrozenStrict"),monitor);
