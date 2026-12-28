import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

import { pinned, select } from "./function-checked.mjs";
import { frozenTemplate, identity } from "./template-object.mjs";

const cases = new Map([
  ["test/language/expressions/tagged-template/cache-different-functions-same-site.js",{"sha256":"02c41937a7b7c37537f416de5ab1c309c3a9a8d5b135e4891a19f9fabb4c8f95","kind":"factory","probes":2,"profile":"templateCache","dynamic":false}],
  ["test/language/expressions/tagged-template/cache-differing-expressions-eval.js",{"sha256":"943f004c1a54e3d481076fa8a033d18deb85ab121a63f92c9f801597881c8f66","kind":"evalDifferent","probes":2,"profile":"templateCacheCompile","dynamic":true}],
  ["test/language/expressions/tagged-template/cache-differing-expressions-new-function.js",{"sha256":"e4b24504bbd389f7c14d1228892a4d50adb35beb6fc62b065032d31fc0cf2610","kind":"functionDifferent","probes":2,"profile":"templateCacheCompile","dynamic":true}],
  ["test/language/expressions/tagged-template/cache-differing-expressions.js",{"sha256":"cb79874ecc0392f98fc17c59dc924559481029a3890f526fe173d9c984b438be","kind":"different","probes":2,"profile":"templateCache","dynamic":false}],
  ["test/language/expressions/tagged-template/cache-differing-raw-strings.js",{"sha256":"1a2bc77f50002ca20b5fc0026d08de9942f50e27864ad2c5c676c819a2696ab6","kind":"raw","probes":3,"profile":"templateCache","dynamic":false}],
  ["test/language/expressions/tagged-template/cache-differing-string-count.js",{"sha256":"a6ed642a059af06394429d7bd8dc3eb17897e934502fab764c1ef66b8211a11e","kind":"count","probes":3,"profile":"templateCache","dynamic":false}],
  ["test/language/expressions/tagged-template/cache-identical-source-eval.js",{"sha256":"08a530bc5122b3172f624a1132d2ced94f78056df1111ac4b755c663c4b3163e","kind":"evalSame","probes":2,"profile":"templateCacheCompile","dynamic":true}],
  ["test/language/expressions/tagged-template/cache-identical-source-new-function.js",{"sha256":"254f85741af71fab6706e7f904b46ce6b9fc23fb35dd1146043adf72d1322ec2","kind":"functionSame","probes":2,"profile":"templateCacheCompile","dynamic":true}],
  ["test/language/expressions/tagged-template/cache-identical-source.js",{"sha256":"cb5bb34b155a3d548f123c2f9da85e1b05b25ef2d8f37aaca32fc221397b4e41","kind":"same","probes":2,"profile":"templateCache","dynamic":false}],
  ["test/language/expressions/tagged-template/cache-same-site.js",{"sha256":"fe2665dcac7ce1821f9310805057803066c1bf6bbedecc264edc5b64ddef5a24","kind":"named","probes":2,"profile":"templateCache","dynamic":false}],
]);


const profiles = new Map(["templateCache","templateCacheCompile"].map(profile =>
  [profile,{flags:[],modes:["sloppy","strict"]}]));
const {verifyEval,permitsEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval,permitsEval};

function checkTemplate(label,proto,value,kind,second) {
  switch (kind) {
    case "raw":
      frozenTemplate(label,proto,value,["안녕"],[second ? "안녕" : "\\uc548\\ub155"]);
      break;
    case "count":
      if (second) frozenTemplate(label,proto,value,["foo${1}bar"],["foo\\${1}bar"]);
      else frozenTemplate(label,proto,value,["foo","bar"]);
      break;
    default:
      frozenTemplate(label,proto,value,["head","tail"]);
  }
}

function message(kind) {
  if (kind === "factory" || kind === "named")
    return "The realm's template cache is for source code locations in a function";
  if (kind === "same" || kind === "functionDifferent")
    return "The realm's template cache is by site, not string contents";
}

function sameSite(kind) {
  return kind === "factory" || kind === "named";
}

// An isolated second observation records both tag assignments and the
// intervening reset. The primary realm retains ordinary var descriptors.
function watchWrites(ctx,label,kind) {
  const log = [], proto = ctx.Array.prototype;
  let current;
  Object.defineProperty(ctx,"previousObject",{
    configurable:true,enumerable:true,
    get() { return current; },
    set(x) {
      assert.ok(log.length < 4,label);
      if (log.length%2) checkTemplate(label,proto,x,kind,log.length===3);
      else assert.equal(x,null,label);
      if (log.length>=2) assert.equal(ctx.firstObject,log[1],label);
      log.push(x);
      current = x;
    }
  });
  return result => {
    assert.equal(result,undefined,label);
    assert.equal(log.length,4,label);
    identity(label,log[1],log[3],sameSite(kind));
    assert.equal(ctx.firstObject,log[1],label);
    assert.equal(ctx.previousObject,log[3],label);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const label = row.path + " [" + mode + "]";
  const {kind,probes} = spec;
  const simple = kind === "raw" || kind === "count";
  const names = ["a","b","firstObject","previousObject","tag","factory","runTemplate"];
  for (const key of names) assert.ok(!(key in ctx),label);
  const arr = ctx.Array.prototype, fp = ctx.Function.prototype;
  const originalEval = ctx.eval, originalFunction = ctx.Function;
  const clean = noFailure(ctx,label);
  let first, second, bare = 0, compared = 0;
  const helpers = ctx.assert;
  const method = sameSite(kind) ? "sameValue" : "notSameValue";
  for (const name of ["sameValue","notSameValue"]) {
    helpers[name] = new Proxy(helpers[name],{apply(fn,self,args) {
      assert.ok(!simple,label);
      assert.equal(self,ctx.assert,label);
      assert.equal(name,method,label);
      assert.equal(bare,1,label);
      assert.equal(compared,0,label);
      const extra = message(kind);
      assert.equal(args.length,extra===undefined ? 2 : 3,label);
      assert.equal(args[2],extra,label);
      assert.equal(args[1],first,label);
      assert.equal(args[1],ctx.firstObject,label);
      second = ctx.previousObject;
      assert.equal(args[0],second,label);
      checkTemplate(label,arr,second,kind,true);
      identity(label,first,second,sameSite(kind));
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,label);
      compared++;
      return result;
    }});
  }
  ctx.assert = new Proxy(helpers,{apply(fn,self,args) {
    assert.equal(args.length,1,label);
    assert.equal(args[0],true,label);
    assert.ok(bare < (simple ? 3 : 1),label);
    if (bare === 0) {
      first = ctx.previousObject;
      checkTemplate(label,arr,first,kind,false);
      assert.equal(ctx.firstObject,simple ? null : first,label);
    } else {
      if (bare === 1) second = ctx.previousObject;
      assert.equal(ctx.previousObject,second,label);
      assert.equal(ctx.firstObject,first,label);
      checkTemplate(label,arr,second,kind,true);
      identity(label,first,second,false);
    }
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,label);
    bare++;
    return result;
  }});
  return output => {
    assert.equal(output,undefined,label);
    clean();
    assert.equal(bare + compared,probes,label);
    assert.equal(ctx.eval,originalEval,label);
    assert.equal(ctx.Function,originalFunction,label);
    const vars = new Map([["firstObject",first],["previousObject",second]]);
    if (!simple) vars.set("a",1);
    if (["different","evalDifferent","functionDifferent"].includes(kind)) vars.set("b",2);
    function callable(name,n) {
      const f = ctx[name];
      assert.equal(typeof f,"function",label);
      assert.equal(Object.getPrototypeOf(f),fp,label);
      expectData(label,f,"name",name,false,false,true);
      expectData(label,f,"length",n,false,false,true);
      vars.set(name,f);
    }
    callable("tag",1);
    if (kind === "factory") callable("factory",0);
    if (kind === "named") callable("runTemplate",0);
    bindings(ctx,label,names,vars);
    trace(row,mode,spec,source,other => watchWrites(other,label,kind));
  };
}

export const templateCache = makeObserver(select(cases,"templateCache"),monitor);
export const templateCacheCompile = makeObserver(select(cases,"templateCacheCompile"),monitor);
