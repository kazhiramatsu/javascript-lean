import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

export const spellingsProfile = "functionNativeSpellings";
const path = "test/staging/sm/Function/function-toString-builtin.js";
const digest = "1a6b48fa652f429a6041b7478862dba3cd35155ce7b63c8c2ec1aee75a1fd652";

const hashes = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["nativeFunctionMatcher.js","277e156a46d4f200e92c0f0d89aebbf5c6e94ca3eae8638f7802365819db0954"]
]);

export function validateNativeSpellingRow(row,profile,allowed,file,sha,includes) {
  assert.equal(profile,allowed,row.path);
  assert.equal(row.path,file,row.path);
  assert.equal(row.sha256,sha,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features],
    ["positive",null,[],["sloppy","strict"],[]],row.path);
  assert.deepEqual(row.includes,includes,row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js",...includes],row.path);
  return profile;
}

export function validateSpellings(row,profile) {
  return validateNativeSpellingRow(row,profile,spellingsProfile,path,digest,["nativeFunctionMatcher.js"]);
}

export function prepareSpellingRealm(row,harness) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const file of row.harness) {
    const text = harness.get(file);
    assert.equal(typeof text,"string",row.path);
    assert.equal(sha256(text),hashes.get(file),row.path);
    new Script(text,{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

const samples = new Script(`(() => {
  function ok(text) {
    try { validateNativeFunctionSource(text); return true; }
    catch (e) { if (e.constructor !== SyntaxError) throw e; return false; }
  }
  const tail = ") { [native code] }";
  const template = String.fromCharCode(96,41,96);
  return ok("function (" + tail) && !ok("function (a=" + template + tail);
})()`,{filename:"native-source-witnesses.js"});

// Same eleven receivers in both scripts. Save references before installing
// a transparent monitor on the shared inherited string conversion method.
export function monitorSpellings(ctx,path,plus) {
  const descriptor = Object.getOwnPropertyDescriptor;
  const fp = ctx.Function.prototype, op = ctx.Object.prototype;
  const original = fp.toString;
  const valueOf = op.valueOf;
  const legacy = descriptor(op,"__proto__");
  const refs = [ctx.Array,op.toString,ctx.decodeURI,ctx.Math.asin,ctx.String.prototype.blink,
    ctx.RegExp.prototype[ctx.Symbol.split],descriptor(ctx.RegExp.prototype,"flags").get,
    legacy.get,legacy.set];
  const labels = ["","","Array","toString","decodeURI","asin","blink","[Symbol.split]",
    "get flags","get __proto__","set __proto__"];
  const events = [], first = [];
  const observer = new Proxy(original,{
    apply(fn,self,actuals) {
      const args = Array.from(actuals);
      const text = Reflect.apply(fn,self,args);
      events.push({self,text,args});
      return text;
    }
  });
  const before = new Proxy(valueOf,{
    apply(fn,self,actuals) {
      const args = Array.from(actuals);
      const out = Reflect.apply(fn,self,args);
      if (typeof self === "function") first.push({self,args,out,prior:events.length});
      return out;
    }
  });
  fp.toString = observer;
  if (plus) op.valueOf = before;
  return () => {
    try {
      assert.equal(fp.toString,observer,path);
      if (plus) assert.equal(op.valueOf,before,path);
    } finally {
      fp.toString = original;
      if (plus) op.valueOf = valueOf;
    }
    assert.equal(events.length,labels.length,path);
    assert.equal(first.length,plus ? labels.length : 0,path);
    for (const [index,{self,text,args}] of events.entries()) {
      assert.deepEqual(args,[],path);
      if (index < 2) {
        assert.equal(self.name,index === 0 ? "bound " : "bound fn",path);
        assert.equal(self.length,0,path);
        assert.equal(Object.getPrototypeOf(self),fp,path);
      } else assert.equal(self,refs[index-2],path);
      if (plus) {
        assert.equal(first[index].prior,index,path);
        assert.equal(first[index].self,self,path);
        assert.equal(first[index].out,self,path);
        assert.deepEqual(first[index].args,[],path);
      }
      assert.equal(text,Reflect.apply(original,self,[]),path);
      assert.equal(text,"function "+labels[index]+"() { [native code] }",path);
    }
    assert.notEqual(events[0].self,events[1].self,path);
  };
}

export function observeSpellings(selection,harness) {
  let observations = 0;
  for (const {source,row,profile} of selection) {
    validateSpellings(row,profile);
    assert.equal(sha256(source),row.sha256,path);
    assert.equal(samples.runInContext(prepareSpellingRealm(row,harness),{timeout:1000}),true,path);
    for (const mode of row.modes) {
      const code = (mode === "strict" ? '"use strict";\n' : "") + source;
      const script = new Script(code,{filename:path});
      for (const audit of [false,true]) {
        const ctx = prepareSpellingRealm(row,harness);
        const finish = audit ? monitorSpellings(ctx,path,true) : null;
        const result = script.runInContext(ctx,{timeout:1000});
        assert.equal(result,undefined,path);
        finish?.();
      }
      observations++;
    }
  }
  return observations;
}
