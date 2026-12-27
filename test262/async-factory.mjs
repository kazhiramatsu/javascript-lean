// External observations. Only the pinned, source-replayed scripts are eligible.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const prefix = "test/built-ins/AsyncFunction/";
const starPath = "test/built-ins/AsyncGeneratorFunction/is-a-constructor.js";
const starProfile = "generatorAsyncFactoryStar";
const plans = {
  "AsyncFunction-construct.js": {"profile":"generatorAsyncFactoryDynamic","checks":[1,2,2,1,2,2],"changing":true},
  "AsyncFunction-is-extensible.js": {"profile":"generatorAsyncFactory","checks":[1],"write":"ctor"},
  "AsyncFunction-is-subclass.js": {"profile":"generatorAsyncFactory","checks":["@func","@proto","truth"]},
  "AsyncFunction-length.js": {"profile":"generatorAsyncFactoryProperty","checks":["verifyProperty"],"descriptor":["ctor","length",1,true]},
  "AsyncFunction-name.js": {"profile":"generatorAsyncFactoryProperty","checks":["verifyProperty"],"descriptor":["ctor","name","AsyncFunction",true]},
  "AsyncFunction-prototype.js": {"profile":"generatorAsyncFactoryProperty","checks":["verifyNotConfigurable","verifyNotWritable","verifyNotEnumerable"],"descriptor":["ctor","prototype","@base",false]},
  "AsyncFunction.js": {"profile":"generatorAsyncFactory","checks":["function"]},
  "AsyncFunctionPrototype-is-extensible.js": {"profile":"generatorAsyncFactory","checks":[1],"write":"base"},
  "AsyncFunctionPrototype-is-not-callable.js": {"profile":"generatorAsyncFactory","checks":["object","typeError","truth","truth"]},
  "AsyncFunctionPrototype-prototype.js": {"profile":"generatorAsyncFactory","checks":["@proto"]},
  "AsyncFunctionPrototype-to-string.js": {"profile":"generatorAsyncFactoryProperty","checks":["AsyncFunction","verifyNotWritable","verifyNotEnumerable","verifyConfigurable"],"descriptor":["base","@@tag","AsyncFunction",true]},
  "instance-construct-throws.js": {"profile":"generatorAsyncFactoryDynamic","checks":["typeError","typeError"],"throws":true},
  "instance-has-name.js": {"profile":"generatorAsyncFactoryProperty","checks":["verifyProperty"],"descriptor":["foo","name","foo",true]},
  "instance-length.js": {"profile":"generatorAsyncFactoryProperty","checks":[0,1,2,"verifyProperty"],"descriptor":["l0","length",0,true]},
  "instance-prototype-property.js": {"profile":"generatorAsyncFactory","checks":["@undefined","truth"]},
  "is-a-constructor.js": {"profile":"generatorAsyncFactoryIntrinsic","checks":["wellKnown","constructor",true]},
  "is-not-a-global.js": {"profile":"generatorAsyncFactory","checks":["referenceError"]},
  "proto-from-ctor-realm.js": {"profile":"generatorAsyncFactoryRealm","checks":["@foreign","@foreign","@foreign","@foreign","@foreign","@foreign"]},
};

function planFor(row,profile) {
  const path = row.path;
  if (path === starPath) {
    assert.equal(profile,starProfile,path);
    return { profile, checks: ["wellKnown","constructor",true] };
  }
  const key = path.slice(prefix.length);
  assert.equal(prefix + key,path,path);
  assert.ok(Object.hasOwn(plans,key),path);
  const plan = plans[key];
  assert.equal(plan.profile,profile,path);
  return plan;
}

export function asyncFactoryMetadata(row,profile) {
  const plan = planFor(row,profile);
  const includes = plan.descriptor ? ["propertyHelper.js"] :
    profile === "generatorAsyncFactoryIntrinsic" || profile === starProfile ? ["isConstructor.js","wellKnownIntrinsicObjects.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,[],["sloppy","strict"]],row.path);
  assert.deepEqual(row.includes,includes,row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js",...includes],row.path);
  assert.equal(row.features.includes("cross-realm"),profile === "generatorAsyncFactoryRealm",row.path);
}

const inspect = new Script(`(() => {
  const star = Object.getPrototypeOf(async function*(){});
  const base = Object.getPrototypeOf(async function(){});
  return { ctor:base.constructor, base, star, proto:Function.prototype, func:Function,
    tag:Symbol.toStringTag, undefined:void 0, referenceError:ReferenceError, typeError:TypeError };
})()`,{filename:"async-function-intrinsics.js"});

function descriptor(entry,plan,refs,path) {
  const [name,key,value,configurable] = plan.descriptor;
  const target = refs[name];
  const property = key === "@@tag" ? refs.tag : key;
  const expected = value === "@base" ? refs.base : value;
  assert.equal(entry.args[0],target,path);
  assert.equal(entry.args[1],property,path);
  assert.ok(entry.before,path);
  assert.equal(entry.before.value,expected,path);
  assert.deepEqual([entry.before.writable,entry.before.enumerable,entry.before.configurable],
    [false,false,configurable],path);
  if (entry.key === "verifyProperty") {
    assert.equal(entry.result,true,path);
    const wanted = entry.args[2];
    if (Object.hasOwn(wanted,"value")) assert.equal(wanted.value,expected,path);
    assert.deepEqual([wanted.writable,wanted.enumerable,wanted.configurable],[false,false,configurable],path);
  } else assert.equal(entry.result,undefined,path);
  const removed = configurable && ["verifyConfigurable","verifyProperty"].includes(entry.key);
  if (removed) assert.equal(entry.after,undefined,path);
  else {
    assert.deepEqual(entry.after,entry.before,path);
    assert.equal(entry.after.value,expected,path);
  }
}

export function monitorAsyncFactory(ctx,row,profile) {
  const path = row.path;
  const plan = planFor(row,profile);
  const refs = inspect.runInContext(ctx,{timeout:1000});
  const isStar = profile === starProfile;
  const binding = isStar ? "AsyncGeneratorFunction" : "AsyncFunction";
  if (isStar) refs.ctor = refs.star.constructor;
  assert.equal(binding in ctx,false,path);
  const events = [];
  let nested = false;
  function hook(owner,key) {
    const native = owner[key];
    assert.equal(typeof native,"function",path);
    owner[key] = new Proxy(native,{
      apply(fn,receiver,args) {
        if (nested) return Reflect.apply(fn,receiver,args);
        const snapshot = () => key.startsWith("verify")
          ? Object.getOwnPropertyDescriptor(args[0],args[1]) : undefined;
        const before = snapshot();
        nested = true;
        try {
          const result = Reflect.apply(fn,receiver,args);
          events.push({key,args,result,before,after:snapshot(),body:ctx.fn,
            replacement:ctx.newTarget?.prototype});
          return result;
        } finally {
          nested = false;
        }
      }
    });
  }
  hook(ctx.assert,"sameValue");
  hook(ctx.assert,"throws");
  hook(ctx,"assert");
  if (plan.descriptor) {
    for (const key of new Set(plan.checks)) {
      if (typeof key === "string" && key.startsWith("verify")) hook(ctx,key);
    }
  }
  if (profile === "generatorAsyncFactoryIntrinsic" || isStar) {
    hook(ctx,"getWellKnownIntrinsicObject");
    hook(ctx,"isConstructor");
  }

  return result => {
    refs.foo = ctx.foo;
    refs.l0 = ctx.l0;
    refs.foreign = ctx.OtherAsyncFunction?.prototype;
    assert.equal(events.length,plan.checks.length,path);
    for (const [i,wanted] of plan.checks.entries()) {
      const e = events[i];
      if (typeof wanted === "string" && wanted.startsWith("verify")) {
        assert.equal(e.key,wanted,path);
        descriptor(e,plan,refs,path);
      } else if (wanted === "wellKnown") {
        assert.equal(e.key,"getWellKnownIntrinsicObject",path);
        assert.equal(e.args[0],"%" + binding + "%",path);
        assert.equal(e.result,refs.ctor,path);
      } else if (wanted === "constructor") {
        assert.equal(e.key,"isConstructor",path);
        assert.equal(e.args[0],refs.ctor,path);
        assert.equal(e.result,true,path);
      } else {
        assert.equal(e.result,undefined,path);
        if (wanted === "truth") {
          assert.equal(e.key,"assert",path);
          assert.equal(e.args[0],true,path);
        } else if (wanted === "referenceError" || wanted === "typeError") {
          assert.equal(e.key,"throws",path);
          assert.equal(e.args[0],refs[wanted],path);
          assert.equal(typeof e.args[1],"function",path);
        } else {
          assert.equal(e.key,"sameValue",path);
          assert.ok(e.args.length >= 2,path);
          const expect = typeof wanted === "string" && wanted.startsWith("@")
            ? refs[wanted.slice(1)] : wanted;
          assert.equal(e.args[0],expect,path);
          assert.equal(e.args[1],expect,path);
        }
      }
    }
    if (binding in ctx) assert.equal(ctx[binding],refs.ctor,path);
    if (plan.checks[0] === "referenceError") assert.equal("AsyncFunction" in ctx,false,path);
    if (plan.write) {
      const d = Object.getOwnPropertyDescriptor(refs[plan.write],"x");
      assert.deepEqual(d,{value:1,writable:true,enumerable:true,configurable:true},path);
    }
    const instance = (f,parent) => {
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),parent,path);
      assert.equal(Object.hasOwn(f,"prototype"),false,path);
      assert.equal(f.prototype,undefined,path);
    };
    if (plan.changing) {
      assert.equal(new Set(events.map(e => e.body)).size,6,path);
      for (const [i,e] of events.entries()) {
        instance(e.body,refs.base);
        assert.equal(e.body.name,"anonymous",path);
        assert.equal(e.body.length,plan.checks[i],path);
      }
    }
    if (plan.throws) {
      instance(ctx.foo,refs.base);
      instance(ctx.instance,refs.base);
      assert.notEqual(ctx.foo,ctx.instance,path);
    }
    if (profile === "generatorAsyncFactoryIntrinsic") {
      instance(result,refs.base);
      assert.equal(result.length,0,path);
    }
    if (isStar) {
      assert.equal(ctx.AsyncGeneratorFunction,refs.ctor,path);
      assert.equal(typeof result,"function",path);
      assert.equal(result.length,0,path);
      assert.equal(Object.getPrototypeOf(result),refs.star,path);
      assert.equal(Object.hasOwn(result,"prototype"),true,path);
      assert.equal(Object.getPrototypeOf(result.prototype),refs.star.prototype,path);
      assert.notEqual(result.prototype,refs.star.prototype,path);
    }
    if (profile === "generatorAsyncFactoryRealm") {
      assert.ok(refs.foreign,path);
      assert.notEqual(refs.foreign,refs.base,path);
      assert.equal(Object.getPrototypeOf(ctx.newTarget),ctx.other.Function.prototype,path);
      const writes = events.map(e => e.replacement);
      assert.deepEqual(writes.slice(0,4),[undefined,null,true,""],path);
      assert.equal(typeof writes[4],"symbol",path);
      assert.equal(writes[5],1,path);
      assert.equal(new Set(events.map(e => e.body)).size,6,path);
      for (const event of events) instance(event.body,refs.foreign);
    }
    if (refs.foo) instance(refs.foo,refs.base);
  };
}
