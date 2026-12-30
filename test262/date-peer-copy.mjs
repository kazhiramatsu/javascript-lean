import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const profile = "datePeerCopy";
const cases = new Map([
  ["test/staging/sm/Date/constructor-one-Date-argument.js",
    {profile,sha256:"85978ced07c7f32c57b40358cc4024adc2b05e0940ea5e9360e344f5eea76aa4"}]
]);
const gate = pinned(cases,new Map([[profile,{flags:[],modes:["sloppy","strict"]}]]));

export function preflight(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),false,row.path);
  return true;
}

export const datePeerCopy = makeObserver(cases,(ctx,row,mode,spec,source) => {
  gate.requireSource(row,spec,source);
  const label = row.path + " [" + mode + "]";
  const {getTime} = ctx.Date.prototype;
  const check = ctx.assert.sameValue;
  const observed = new Set();
  let peer, homeFunction;
  const host = Object.freeze({
    __proto__:null,
    createRealm(...args) {
      assert.equal(this,host,label);
      assert.equal(args.length,0,label);
      assert.equal(peer,undefined,label);
      assert.equal(observed.size,2,label);
      const fresh = scriptContext({codeGeneration:{strings:false,wasm:false}});
      peer = new Script("globalThis").runInContext(fresh,{timeout:1000});
      for (const key of ["Object","Date","Function"]) assert.notEqual(peer[key],ctx[key],label);
      assert.notEqual(peer.Date.prototype,ctx.Date.prototype,label);
      assert.equal(typeof peer.Date.prototype.valueOf,"function",label);
      assert.equal(typeof peer.Date.prototype.toString,"function",label);
      return Object.freeze({__proto__:null,global:peer});
    }
  });
  Object.setPrototypeOf(host.createRealm,null);
  Object.freeze(host.createRealm);
  assert.equal("$262" in ctx,false,label);
  Object.defineProperty(ctx,"$262",{value:host});
  ctx.assert.sameValue = function(a,b) {
    const index = observed.size;
    assert.ok(index < 4,label);
    const foreign = index >= 2;
    const expected = foreign ? 3141592654 : 8675309;
    assert.equal(a,expected,label);
    assert.equal(b,expected,label);
    if (foreign) {
      assert.equal(ctx.D,peer.Date,label);
      assert.equal(ctx.Date.prototype.valueOf,homeFunction,label);
    }
    const proto = (foreign ? peer : ctx).Date.prototype;
    assert.equal(proto.toString,null,label);
    if (index % 2) {
      assert.equal(typeof proto.valueOf,"function",label);
      assert.equal(Object.getPrototypeOf(proto.valueOf),ctx.Function.prototype,label);
      if (index === 1) homeFunction = proto.valueOf;
      else assert.notEqual(proto.valueOf,homeFunction,label);
    } else {
      assert.equal(proto.valueOf,null,label);
    }
    assert.equal(Object.getPrototypeOf(ctx.d),ctx.Date.prototype,label);
    assert.equal(Reflect.apply(getTime,ctx.d,[]),expected,label);
    assert.ok(!observed.has(ctx.d),label);
    observed.add(ctx.d);
    return Reflect.apply(check,this,[a,b]);
  };
  return result => {
    assert.equal(result,undefined,label);
    assert.equal(observed.size,4,label);
    assert.equal(ctx.D,peer.Date,label);
    assert.equal(ctx.Date.prototype.valueOf,homeFunction,label);
  };
});
