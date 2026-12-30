import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const profile = "dateDefaultRows";
const cases = new Map([
  ["test/staging/sm/Date/defaultvalue.js",
    {profile,sha256:"45a22f3b2080e6295613118b9f0373827c4764824728bab670b529bb23cc574a"}],
]);
const gate = pinned(cases,new Map([[profile,{flags:[],modes:["sloppy","strict"]}]]));

export function preflight(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),false,row.path);
  return true;
}

// Observe the actual host boundary without replacing either Date or
// Date.prototype. Each realm independently supplies its display suffix.
function sample(global,label) {
  const C = global.Date;
  const proto = C.prototype;
  const d = new C(2010,1,1);
  assert.equal(Object.getPrototypeOf(d),proto,label);
  assert.equal(d.getTime(),1264982400000,label);
  assert.ok(d.getTimezoneOffset() === 0,label);
  const ds = d.toString();
  assert.equal(typeof ds,"string",label);
  assert.equal(new C(2010,1,1).toString(),ds,label);
  const head = "Mon Feb 01 2010 00:00:00 GMT+0000";
  assert.ok(ds === head || (ds.startsWith(head + " (") && ds.endsWith(")")),label);
  assert.ok(ds.length <= Math.floor(Number.MAX_SAFE_INTEGER / 2),label);
  const groups = [
    [true,true,true], [ds+"5",12,ds+"5"], [ds+ds,10,ds+ds],
    [17,17,73], [true,true,true],
  ];
  return {C,proto,ds,methods:[proto.toString,proto.valueOf,proto[global.Symbol.toPrimitive]],
    values:groups.flatMap(xs=>[...xs,...xs])};
}

function unchanged(global,before,label) {
  const after = sample(global,label);
  assert.equal(after.C,before.C,label);
  assert.equal(after.proto,before.proto,label);
  assert.equal(after.ds,before.ds,label);
  for (let i=0; i<3; i++) assert.equal(after.methods[i],before.methods[i],label);
}

export const dateDefaultRows = makeObserver(cases,(ctx,row,mode,spec,source) => {
  gate.requireSource(row,spec,source);
  const label = row.path + " [" + mode + "]";
  const home = sample(ctx,label);
  const compare = ctx.assert.sameValue;
  let peer, foreign, count = 0;
  const host = Object.freeze({
    __proto__:null,
    createRealm(...args) {
      assert.equal(this,host,label);
      assert.equal(args.length,0,label);
      assert.equal(peer,undefined,label);
      assert.equal(count,30,label);
      const fresh = scriptContext({codeGeneration:{strings:false,wasm:false}});
      peer = new Script("globalThis").runInContext(fresh,{timeout:1000});
      foreign = sample(peer,label);
      for (const k of ["Object","Date","Function"]) assert.notEqual(peer[k],ctx[k],label);
      assert.notEqual(foreign.proto,home.proto,label);
      assert.equal(peer.Symbol.toPrimitive,ctx.Symbol.toPrimitive,label);
      return Object.freeze({__proto__:null,global:peer});
    }
  });
  Object.setPrototypeOf(host.createRealm,null);
  Object.freeze(host.createRealm);
  assert.equal("$262" in ctx,false,label);
  Object.defineProperty(ctx,"$262",{value:host});
  ctx.assert.sameValue = function(a,b) {
    assert.equal(arguments.length,2,label);
    assert.ok(count < 60,label);
    const phase = count < 30 ? home : foreign;
    assert.ok(phase,label);
    const expected = phase.values[count % 30];
    assert.equal(a,expected,label);
    assert.equal(b,expected,label);
    count++;
    return Reflect.apply(compare,this,[a,b]);
  };
  return result => {
    assert.equal(result,undefined,label);
    assert.equal(count,60,label);
    assert.ok(peer,label);
    unchanged(ctx,home,label);
    unchanged(peer,foreign,label);
  };
});
