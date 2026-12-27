// External observations on the proof-replayed original scripts only.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { types } from "node:util";

const prefix = "test/built-ins/AsyncGeneratorFunction/";
const expected = {
  "instance-await-expr-in-param.js": {"profile":"asyncGeneratorConstruct","checks":["syntax"]},
  "instance-yield-expr-in-param.js": {"profile":"asyncGeneratorConstruct","checks":["syntax"]},
  "invoked-as-constructor-no-arguments.js": {"profile":"asyncGeneratorConstruct","checks":["undefined",true]},
  "invoked-as-function-multiple-arguments.js": {"profile":"asyncGeneratorConstruct","checks":[5,false,"undefined",true]},
  "invoked-as-function-no-arguments.js": {"profile":"asyncGeneratorConstruct","checks":["undefined",true]},
  "invoked-as-function-single-argument.js": {"profile":"asyncGeneratorConstruct","checks":[1,false,"undefined",true]},
  "proto-from-ctor-realm-prototype.js": {"profile":"generatorConstructRealms","checks":["bBase","aProto","truth",1]},
  "proto-from-ctor-realm.js": {"profile":"generatorConstructRealm","checks":["bBase","bBase","bBase","bBase","bBase","bBase"]},
};
const intrinsics = new Script(`(() => {
  const base = Object.getPrototypeOf(async function*(){});
  return { base, proto:base.prototype, promise:Promise.prototype, syntax:SyntaxError };
})()`,{ filename:"async-generator-constructor-observations.js" });

function planFor(path,profile) {
  assert.ok(path.startsWith(prefix),path);
  const key = path.slice(prefix.length);
  assert.ok(Object.hasOwn(expected,key),path);
  const plan = expected[key];
  assert.equal(plan.profile,profile,path);
  return plan;
}

export function constructMetadata(row,profile) {
  planFor(row.path,profile);
  const asyncFlag = profile === "asyncGeneratorConstruct";
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,asyncFlag ? ["async"] : [],["sloppy","strict"]],row.path);
  assert.deepEqual(row.includes,[],row.path);
  assert.deepEqual(row.harness,asyncFlag ? ["assert.js","sta.js","doneprintHandle.js"] :
    ["assert.js","sta.js"],row.path);
  assert.ok(row.features.includes("async-iteration"),row.path);
  assert.equal(row.features.includes("cross-realm"),!asyncFlag,row.path);
  if (!asyncFlag) assert.ok(row.features.includes("Reflect"),row.path);
}

export function monitorConstruct(ctx,path,profile) {
  const { checks } = planFor(path,profile);
  const asyncFlag = profile === "asyncGeneratorConstruct";
  const split = profile === "generatorConstructRealms";
  const { base,proto,promise,syntax } = intrinsics.runInContext(ctx,{timeout:1000});
  const events = [];
  function hook(target,key) {
    const original = target[key];
    assert.equal(typeof original,"function",path);
    target[key] = new Proxy(original,{
      apply(fn,receiver,args) {
        const result = Reflect.apply(fn,receiver,args);
        events.push({key,args,result,body:ctx.fn,binding:ctx.realmA?.calls,
          replacement:ctx.newTarget?.prototype});
        return result;
      }
    });
  }
  hook(ctx.assert,"sameValue");
  hook(ctx.assert,"throws");
  hook(ctx,"assert");
  if (asyncFlag) hook(ctx,"$DONE");

  return result => {
    assert.equal(events.length,checks.length + Number(asyncFlag),path);
    const bBase = (split ? ctx.bAsyncGeneratorFunction : ctx.OtherAsyncGeneratorFunction)?.prototype;
    const aProto = ctx.aAsyncGeneratorPrototype;
    const values = { bBase, aProto, undefined:undefined };
    for (const [i,expected] of checks.entries()) {
      const e = events[i];
      assert.equal(e.result,undefined,path);
      if (expected === "syntax") {
        assert.equal(e.key,"throws",path);
        assert.equal(e.args[0],syntax,path);
        assert.equal(typeof e.args[1],"function",path);
      } else if (expected === "truth") {
        assert.equal(e.key,"assert",path);
        assert.equal(e.args[0],true,path);
      } else {
        assert.equal(e.key,"sameValue",path);
        assert.ok(e.args.length >= 2,path);
        const expectedValue = typeof expected === "string" ? values[expected] : expected;
        assert.equal(e.args[0],expectedValue,path);
        assert.equal(e.args[1],expectedValue,path);
      }
    }
    if (asyncFlag) {
      assert.equal(ctx.AsyncGeneratorFunction,base.constructor,path);
      assert.ok(types.isPromise(result),path);
      assert.equal(Object.getPrototypeOf(result),promise,path);
      const done = events.at(-1);
      assert.equal(done.key,"$DONE",path);
      assert.equal(done.args.length,1,path);
      assert.equal(done.args[0],undefined,path);
      if (checks[0] === "syntax") {
        assert.equal(Object.getPrototypeOf(ctx.withinAsyncGenerator),base,path);
      } else {
        assert.equal(Object.getPrototypeOf(ctx.g),base,path);
        assert.equal(ctx.g.name,"anonymous",path);
        assert.equal(Object.getPrototypeOf(ctx.g.prototype),proto,path);
        assert.equal(Object.getPrototypeOf(ctx.iter),ctx.g.prototype,path);
      }
      return;
    }
    assert.equal(result,undefined,path);
    assert.ok(bBase,path);
    assert.notEqual(bBase,base,path);
    assert.equal(Object.getPrototypeOf(ctx.fn),bBase,path);
    const foreign = split ? ctx.realmB : ctx.other;
    assert.equal(Object.getPrototypeOf(ctx.newTarget),foreign.Function.prototype,path);
    if (split) {
      assert.deepEqual(events.map(e => e.binding),[0,0,0,1],path);
      assert.ok(events.every(e => e.replacement === null),path);
      assert.equal(aProto,ctx.aAsyncGeneratorFunction.prototype.prototype,path);
      assert.notEqual(aProto,bBase.prototype,path);
      assert.equal(Object.getPrototypeOf(ctx.fn.prototype),aProto,path);
      assert.equal(Object.getPrototypeOf(ctx.gen),ctx.fn.prototype,path);
      assert.ok(ctx.gen instanceof ctx.realmA.Object,path);
      assert.ok(!(ctx.gen instanceof ctx.realmB.Object),path);
      assert.equal(ctx.realmA.calls,1,path);
      assert.equal(Object.hasOwn(ctx.realmB,"calls"),false,path);
      assert.equal(Object.hasOwn(ctx,"calls"),false,path);
    } else {
      assert.equal(new Set(events.map(e => e.body)).size,6,path);
      assert.equal(new Set(events.map(e => e.body.prototype)).size,6,path);
      const replacements = events.map(e => e.replacement);
      assert.deepEqual(replacements.slice(0,4),[undefined,null,true,""],path);
      assert.equal(typeof replacements[4],"symbol",path);
      assert.equal(replacements[5],1,path);
      for (const e of events) {
        assert.equal(Object.getPrototypeOf(e.body),bBase,path);
        assert.equal(Object.getPrototypeOf(e.body.prototype),proto,path);
      }
    }
  };
}
