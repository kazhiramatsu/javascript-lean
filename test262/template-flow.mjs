import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

import { frozenTemplate, identity } from "./template-object.mjs";

const cases = new Map([
  ["test/language/expressions/tagged-template/chained-application.js",{"sha256":"7b93d9fc6570af213cf89520a1ffd9d6ee1a719fd6846de22295a7ffe82c4256","kind":"chain","probes":5,"profile":"templateFlow"}],
  ["test/language/expressions/tagged-template/constructor-invocation.js",{"sha256":"20674679a74ad8b99db655d9103e5418f37bf2f6fbcda36d7f14d3f0290f7a6b","kind":"construct","probes":5,"profile":"templateFlow"}],
  ["test/language/expressions/tagged-template/template-object-template-map.js",{"sha256":"ce16a6bc5e27912cf83c6c87d3041dbeb5996772519f433185824446e6a7914f","kind":"counter","probes":5,"profile":"templateFlow"}],
]);


function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const {kind,probes} = spec;
  const clean = noFailure(ctx,path);
  const ap = ctx.Array.prototype;
  const fp = ctx.Function.prototype;
  const globals = {
    chain:["callCount","expected","tag","result"],
    construct:["Constructor","tag","arg","instance","templateObject"],
    counter:["expect","cache","site","sameSite","tag"]
  }[kind];
  for (const k of globals) assert.equal(k in ctx,false,path);
  let seen = 0;
  let initialInstance, initialTemplate;
  function observe(bare,args) {
    assert.ok(seen < probes,path);
    const i = seen++;
    let values;
    if (kind === "chain") {
      assert.equal(bare,false,path);
      const text = ["x","y","z"];
      assert.equal(ctx.callCount,Math.min(i,3),path);
      if (i < 3) {
        assert.equal(ctx.expected[i],text[i],path);
        values = [text[i],text[i]];
      } else values = i === 3 ? [3,3] : [ctx.tag,ctx.tag];
    } else if (kind === "construct") {
      assert.equal(bare,i === 0,path);
      assert.equal(Object.getPrototypeOf(ctx.instance),ctx.Constructor.prototype,path);
      assert.equal(Reflect.ownKeys(ctx.instance).length,0,path);
      if (i === 0) {
        initialInstance = ctx.instance;
        initialTemplate = ctx.templateObject;
        frozenTemplate(path,ap,initialTemplate,["first template"]);
      }
      if (i < 3) {
        assert.equal(ctx.instance,initialInstance,path);
        assert.equal(ctx.templateObject,initialTemplate,path);
        assert.equal(ctx.arg,undefined,path);
      } else {
        assert.notEqual(ctx.instance,initialInstance,path);
        frozenTemplate(path,ap,ctx.templateObject,["second template"]);
        identity(path,initialTemplate,ctx.templateObject,false);
        assert.equal(ctx.arg,"constructor argument",path);
      }
      values = [
        [true],["first template","first template"],[undefined,undefined],
        ["second template","second template","tagging function"],
        ["constructor argument","constructor argument"]
      ][i];
    } else {
      assert.equal(bare,true,path);
      assert.equal(ctx.site,5,path);
      assert.equal(ctx.cache.length,5,path);
      frozenTemplate(path,ap,ctx.cache[i],["",""]);
      identity(path,ctx.cache[i],ctx.expect,i !== 2);
      values = [true];
    }
    assert.equal(args.length,values.length,path);
    values.forEach((v,n)=>assert.equal(args[n],v,path));
  }
  function tap(fn,bare) {
    return new Proxy(fn,{apply(target,self,args) {
      observe(bare,args);
      const out = Reflect.apply(target,self,args);
      assert.equal(out,undefined,path);
      return out;
    }});
  }
  ctx.assert.sameValue = tap(ctx.assert.sameValue,false);
  ctx.assert = tap(ctx.assert,true);
  return result => {
    assert.equal(result,undefined,path);
    clean();
    assert.equal(seen,probes,path);
    for (const k of globals) expectData(path,ctx,k,ctx[k],true,true,false);
    assert.equal(typeof ctx.tag,"function",path);
    assert.equal(Object.getPrototypeOf(ctx.tag),fp,path);
    assert.equal(ctx.tag.length,1,path);
    if (kind === "chain") {
      assert.equal(ctx.result,ctx.tag,path);
      assert.equal(ctx.callCount,3,path);
      assert.equal(ctx.expected.length,3,path);
      assert.equal(Object.getPrototypeOf(ctx.expected),ap,path);
    } else if (kind === "construct") {
      assert.notEqual(ctx.Constructor,ctx.tag,path);
      assert.equal(Object.getPrototypeOf(ctx.Constructor),fp,path);
    } else {
      assert.equal(Object.getPrototypeOf(ctx.cache),ap,path);
      assert.equal(ctx.expect,ctx.cache[0],path);
      assert.equal(Object.getPrototypeOf(ctx.sameSite),fp,path);
      assert.notEqual(ctx.sameSite,ctx.tag,path);
    }
  };
}
export const templateFlow = makeObserver(cases,monitor);
