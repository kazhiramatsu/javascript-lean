// Checked Scripts only. The table is for independent host comparison.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const plans = {
  "AsyncGeneratorFunction/extensibility.js": {"profile":"generatorAsyncMeta","checks":["true"]},
  "AsyncGeneratorFunction/has-instance.js": {"profile":"generatorAsyncMetaDynamic","checks":["true","true","true","true"]},
  "AsyncGeneratorFunction/instance-construct-throws.js": {"profile":"generatorAsyncMetaDynamic","checks":["throws"]},
  "AsyncGeneratorFunction/instance-length.js": {"profile":"generatorAsyncMetaDynamicProperty","checks":["verify",0,0,1,2,2],"descriptor":["inline","length",0,false,true]},
  "AsyncGeneratorFunction/instance-name.js": {"profile":"generatorAsyncMetaDynamicProperty","checks":["verify"],"descriptor":["instance","name","anonymous",false,true]},
  "AsyncGeneratorFunction/instance-prototype.js": {"profile":"generatorAsyncMetaDynamicProperty","checks":["object","@gen","verify"],"descriptor":["instance","prototype","instancePrototype",true,false]},
  "AsyncGeneratorFunction/length.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["ctor","length",1,false,true]},
  "AsyncGeneratorFunction/name.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["ctor","name","AsyncGeneratorFunction",false,true]},
  "AsyncGeneratorFunction/prototype/Symbol.toStringTag.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["base","@@toStringTag","AsyncGeneratorFunction",false,true]},
  "AsyncGeneratorFunction/prototype/constructor.js": {"profile":"generatorAsyncMetaProperty","checks":["@ctor","verify"],"descriptor":["base","constructor","@ctor",false,true]},
  "AsyncGeneratorFunction/prototype/extensibility.js": {"profile":"generatorAsyncMeta","checks":["true"]},
  "AsyncGeneratorFunction/prototype/not-callable.js": {"profile":"generatorAsyncMeta","checks":["object","throws","true","true"]},
  "AsyncGeneratorFunction/prototype/prop-desc.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["ctor","prototype","@base",false,false]},
  "AsyncGeneratorFunction/prototype/prototype.js": {"profile":"generatorAsyncMetaProperty","checks":["@gen","verify"],"descriptor":["base","prototype","@gen",false,true]},
  "AsyncGeneratorPrototype/Symbol.toStringTag.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["gen","@@toStringTag","AsyncGenerator",false,true]},
  "AsyncGeneratorPrototype/constructor.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["gen","constructor","@base",false,true]},
  "AsyncGeneratorPrototype/next/length.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["next","length",1,false,true]},
  "AsyncGeneratorPrototype/next/name.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["next","name","next",false,true]},
  "AsyncGeneratorPrototype/next/prop-desc.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["gen","next","@next",true,true]},
  "AsyncGeneratorPrototype/return/length.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["return","length",1,false,true]},
  "AsyncGeneratorPrototype/return/name.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["return","name","return",false,true]},
  "AsyncGeneratorPrototype/return/prop-desc.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["gen","return","@return",true,true]},
  "AsyncGeneratorPrototype/throw/length.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["throw","length",1,false,true]},
  "AsyncGeneratorPrototype/throw/name.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["throw","name","throw",false,true]},
  "AsyncGeneratorPrototype/throw/prop-desc.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["gen","throw","@throw",true,true]},
  "AsyncIteratorPrototype/Symbol.asyncIterator/length.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["self","length",0,false,true]},
  "AsyncIteratorPrototype/Symbol.asyncIterator/name.js": {"profile":"generatorAsyncMetaProperty","checks":["verify"],"descriptor":["self","name","[Symbol.asyncIterator]",false,true]},
  "AsyncIteratorPrototype/Symbol.asyncIterator/prop-desc.js": {"profile":"generatorAsyncMetaProperty","checks":["function","verify"],"descriptor":["iter","@@asyncIterator","@self",true,true]},
  "AsyncIteratorPrototype/Symbol.asyncIterator/return-val.js": {"profile":"generatorAsyncMeta","checks":["receiverObject","receiverSymbol",4,"receiverBig","receiverTrue","receiverUndefined","receiverNull"]},
};

function planFor(row, profile) {
  const key = row.path.slice("test/built-ins/".length);
  assert.equal(row.path, "test/built-ins/"+key, row.path);
  assert.ok(Object.hasOwn(plans,key),row.path);
  const plan = plans[key];
  assert.equal(plan.profile,profile,row.path);
  return plan;
}

export function asyncMetaMetadata(row,profile) {
  const plan = planFor(row,profile);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,[],["sloppy","strict"]],row.path);
  assert.deepEqual(row.includes,plan.descriptor ? ["propertyHelper.js"] : [],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js",...row.includes],row.path);
  assert.ok(row.features.includes("async-iteration"),row.path);
}

const intrinsics = new Script(`(() => {
  const base = Object.getPrototypeOf(async function*(){});
  const ctor = base.constructor;
  const gen = base.prototype;
  const iter = Object.getPrototypeOf(gen);
  return { base, ctor, gen, iter, self:iter[Symbol.asyncIterator],
    next:gen.next, return:gen.return, throw:gen.throw, ObjectPrototype:Object.prototype, TypeError };
})()`,{filename:"generator-async-meta-intrinsics.js"});

function validateDescriptor(entry, descriptor, refs, ctx, path) {
  const [role,prop,wanted,writable,configurable] = descriptor;
  const [target,key,expected] = entry.args;
  const symbol = prop.startsWith("@@");
  assert.equal(key,symbol ? Symbol[prop.slice(2)] : prop,path);
  if (role === "instance" || role === "inline") {
    assert.equal(typeof target,"function",path);
    assert.equal(Object.getPrototypeOf(target),refs.base,path);
    if (role === "instance") assert.equal(target,ctx.instance,path);
    else assert.notEqual(target,ctx.instance,path);
  } else assert.equal(target,refs[role],path);
  const before = entry.before;
  assert.ok(before && Object.hasOwn(before,"value"),path);
  const actual = before.value;
  if (wanted === "instancePrototype") {
    assert.equal(Object.getPrototypeOf(actual),refs.gen,path);
    assert.notEqual(actual,refs.gen,path);
  } else if (typeof wanted === "string" && wanted.startsWith("@")) {
    assert.equal(actual,refs[wanted.slice(1)],path);
  } else assert.equal(actual,wanted,path);
  assert.deepEqual([before.writable,before.enumerable,before.configurable],
    [writable,false,configurable],path);
  assert.deepEqual([expected.writable,expected.enumerable,expected.configurable],
    [writable,false,configurable],path);
  if (Object.hasOwn(expected,"value")) assert.equal(expected.value,actual,path);
  if (configurable) {
    assert.equal(entry.after,undefined,path);
    assert.equal(Object.hasOwn(target,key),false,path);
  } else {
    assert.deepEqual(entry.after,before,path);
    assert.equal(entry.after.value,actual,path);
  }
}

function validateSame(entry, wanted, refs, path) {
  assert.equal(entry.key,"sameValue",path);
  assert.ok(entry.args.length >= 2,path);
  const [v,y] = entry.args;
  assert.equal(v,y,path);
  if (wanted === "receiverObject") {
    assert.equal(Object.getPrototypeOf(v),refs.ObjectPrototype,path);
    assert.deepEqual(Reflect.ownKeys(v),[],path);
  } else if (wanted === "receiverSymbol") {
    assert.equal(typeof v,"symbol",path);
    assert.equal(v.description,undefined,path);
  } else if (wanted === "receiverBig") assert.equal(v,4n,path);
  else if (wanted === "receiverTrue") assert.equal(v,true,path);
  else if (wanted === "receiverNull") assert.equal(v,null,path);
  else if (wanted === "receiverUndefined") assert.equal(v,undefined,path);
  else if (typeof wanted === "string" && wanted.startsWith("@")) {
    assert.equal(v,refs[wanted.slice(1)],path);
  } else assert.equal(v,wanted,path);
}

// Nested assertions made by the property helper are part of that helper's
// own operation. Record each outer call once, with its before/after state.
export function monitorAsyncMeta(ctx,row,profile) {
  const path = row.path;
  const {checks,descriptor} = planFor(row,profile);
  const refs = intrinsics.runInContext(ctx,{timeout:1000});
  const log = [];
  let inHelper = false;
  function observe(owner,key) {
    const native = owner[key];
    assert.equal(typeof native,"function",path);
    owner[key] = new Proxy(native,{
      apply(fn,self,args) {
        if (inHelper) return Reflect.apply(fn,self,args);
        const inspect = () => key === "verifyProperty" ?
          Object.getOwnPropertyDescriptor(args[0],args[1]) : undefined;
        const before = inspect();
        inHelper = true;
        try {
          const result = Reflect.apply(fn,self,args);
          log.push({key,args,before,result,after:inspect()});
          return result;
        } finally {
          inHelper = false;
        }
      },
    });
  }
  observe(ctx.assert,"sameValue");
  observe(ctx.assert,"throws");
  observe(ctx,"assert");
  if (descriptor) observe(ctx,"verifyProperty");
  return result => {
    assert.equal(log.length,checks.length,path);
    for (const [i,wanted] of checks.entries()) {
      const item = log[i];
      if (wanted === "verify") {
        assert.equal(item.key,"verifyProperty",path);
        assert.equal(item.result,true,path);
        validateDescriptor(item,descriptor,refs,ctx,path);
      } else {
        assert.equal(item.result,undefined,path);
        if (wanted === "true") {
          assert.equal(item.key,"assert",path);
          assert.equal(item.args[0],true,path);
        } else if (wanted === "throws") {
          assert.equal(item.key,"throws",path);
          assert.equal(item.args[0],refs.TypeError,path);
          assert.equal(typeof item.args[1],"function",path);
        } else validateSame(item,wanted,refs,path);
      }
    }
    assert.equal(result,checks.at(-1) === "verify" ? true : undefined,path);
  };
}
