// A nested evalScript is a fresh Script, never a direct eval.
// The returned function is non-strict even in the strict driver.
// The feature label alone does not imply that a tail call is taken.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const path = "test/built-ins/Proxy/revocable/tco-fn-realm.js";
const digest = "dfd2d5bfc39ea689f7bb9fcde6a6f72644a8a9ba64a982a38b36e778570a11b3";
const payload = "3dc205a941d4a0f10b4745c891833dc791f47313b027d7c5e9d54f2009dc01be";
const run = (ctx,body) => new Script(body,{filename:path}).runInContext(ctx,{timeout:1000});

export function proxyRevokeMetadata(row,profile) {
  assert.equal(profile,"proxyRevoke");
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,["onlyStrict"],["strict"],["Proxy","tail-call-optimization"],
      [],["assert.js","sta.js"]],path);
}

// Install just this factory after the usual harness, in place of the
// generic global-only factoryHost. No nested $262 or string codegen.
export function proxyRevokeHost(ctx,row,source) {
  proxyRevokeMetadata(row,"proxyRevoke");
  assert.equal(sha256(source),digest,path);
  let other, global, result, evaluated;
  const host = Object.freeze({
    createRealm() {
      assert.equal(other,undefined,path);
      other = scriptContext({codeGeneration:{strings:false,wasm:false}});
      global = run(other,"globalThis");
      assert.notEqual(global.TypeError,ctx.TypeError,path);
      assert.notEqual(global.Function,ctx.Function,path);
      assert.equal(global.$262,undefined,path);
      return Object.freeze({
        global,
        evalScript(text) {
          assert.equal(evaluated,undefined,path);
          assert.equal(typeof text,"string",path);
          assert.equal(sha256(text),payload,path);
          evaluated = text;
          result = run(other,text);
          assert.equal(typeof result,"function",path);
          assert.equal(Object.getPrototypeOf(result),global.Function.prototype,path);
          return result;
        },
      });
    },
  });
  Object.defineProperty(ctx,"$262",{value:host});
  return () => {
    assert.equal(typeof evaluated,"string",path);
    assert.equal(ctx.other.global,global,path);
    assert.equal(ctx.F,result,path);
    const body = Reflect.apply(global.Function.prototype.toString,result,[]);
    assert.equal(evaluated.trim(),"(" + body + ")",path);
    // The fresh Script gets no caller directive. These two controls
    // expose OrdinaryCallBindThis independently of the Proxy exception.
    assert.equal(run(other,"(function(){return this;})()"),global,path);
    assert.equal(run(other,"'use strict'; (function(){return this;})()"),undefined,path);
    // The original assertion has already run. A fresh invocation
    // creates another revoker and directly exposes the thrown object.
    assert.throws(() => run(ctx,"'use strict'; F();"),err => {
      assert.equal(err.constructor,global.TypeError,path);
      assert.equal(Object.getPrototypeOf(err),global.TypeError.prototype,path);
      assert.notEqual(err.constructor,ctx.TypeError,path);
      return true;
    });
  };
}
