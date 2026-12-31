import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";
import { spreads } from "./sm-target-call.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropBasicGetter.js",{"sha256":"f17e807b4f9929970f1dfce98c85525d8bbd11d77627c85fd8a311b802f6245d","kind":"getters","probes":3,"profile":"smSuperEval","dynamic":true}],
  ["test/staging/sm/class/superPropDerivedCalls.js",{"sha256":"9e6642a829eb9cd246aa00bdf82beb2676144fcda9c49ee2ad4db75d805912b0","kind":"exercise","probes":30,"profile":"smSuperEval","dynamic":true}],
]);

const gate = pinned(cases, new Map([
  ["smSuperEval", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smSuperEval") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// eval remains the realm intrinsic. It must inherit the current method
// environment, including v for the setter and the original receiver.
export const smSuperEval = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  gate.requireSource(row,spec,source);
  const basic = spec.kind === "getters";
  const direct = ctx.eval, check = ctx.assert.sameValue;
  const iterations = basic ? null : spreads(ctx,path,() => [1,2,3]);
  let self, count = 0;
  function data(name,expected) {
    const d = Object.getOwnPropertyDescriptor(self,name);
    assert.equal(d.value,expected,path);
    assert.ok(d.writable && d.enumerable && d.configurable,path);
  }
  function writes(i) {
    data("_prop",i >= 6 ? 1 : 0);
    data("methodCalled",i >= 1);
    data("getterCalled",i >= 5);
    data("setterCalled",i >= 6);
  }
  ctx.assert.sameValue = new Proxy(check,{apply(fn,receiver,args) {
    assert.equal(receiver,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(ctx.eval,direct,path);
    assert.ok(count < spec.probes,path);
    if (!count) {
      self = basic ? ctx.derivedInstance : args[0];
      assert.ok(self && typeof self === "object",path);
    }
    const i = count % 10;
    const expected = basic ? [15,15,30][i] : [self,1,2,3,self,self,true,true,true,1][i];
    assert.equal(args[0],expected,path);
    assert.equal(args[1],expected,path);
    if (basic) data("_prop",expected);
    else {
      if (!i) iterations.beforeCall(count === 0);
      writes(i);
    }
    const out = Reflect.apply(fn,receiver,args);
    assert.equal(out,undefined,path);
    count++;
    return out;
  }});
  return result => {
    ctx.assert.sameValue = check;
    iterations?.finish(1,4);
    assert.equal(result,undefined,path);
    assert.equal(count,spec.probes,path);
    assert.equal(ctx.eval,direct,path);
    const lookup = name => new Script(name).runInContext(ctx,{timeout:1000});
    assert.equal(lookup("derivedInstance"),self,path);
    const home = lookup("derived").prototype, base = lookup("base").prototype;
    assert.equal(Object.getPrototypeOf(self),home,path);
    assert.equal(Object.getPrototypeOf(home),base,path);
    assert.equal(Object.hasOwn(ctx,"derivedInstance"),basic,path);
    const accessor = (object,key) => {
      const d = Object.getOwnPropertyDescriptor(object,key);
      assert.equal(typeof d.get,"function",path);
      assert.equal(d.get.length,0,path);
      assert.equal(typeof d.set,"function",path);
      assert.equal(d.set.length,1,path);
      assert.ok(!d.enumerable && d.configurable,path);
      return d;
    };
    assert.deepEqual(Reflect.ownKeys(self),basic ? ["_prop"] :
      ["_prop","methodCalled","setterCalled","getterCalled"],path);
    if (basic) {
      accessor(home,"a");
      accessor(home,"b");
      data("_prop",30);
    } else {
      const inherited = accessor(base,"prop"), shadow = accessor(home,"prop");
      assert.notEqual(inherited.get,shadow.get,path);
      assert.notEqual(inherited.set,shadow.set,path);
      assert.notEqual(home.method,base.method,path);
      assert.equal(home.method.length,0,path);
      assert.equal(base.method.length,3,path);
      writes(9);
    }
  };
});
