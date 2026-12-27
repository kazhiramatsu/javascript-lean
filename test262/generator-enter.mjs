import assert from "node:assert/strict";
import { Script } from "node:vm";

const known = new Map([
  ["test/language/expressions/async-generator/default-proto.js",{"profile":"generatorFallback","features":["async-iteration","Symbol"],"asyn":true,"checks":6}],
  ["test/language/expressions/async-generator/eval-body-proto-realm.js",{"profile":"generatorRealm","features":["async-iteration","cross-realm","Symbol"],"asyn":true,"checks":6}],
  ["test/language/expressions/async-generator/generator-created-after-decl-inst.js",{"profile":"generatorInit","features":["async-iteration"],"asyn":true,"checks":1}],
  ["test/language/expressions/generators/generator-created-after-decl-inst.js",{"profile":"generatorInit","features":["generators"],"asyn":false,"checks":1}],
  ["test/language/statements/async-generator/generator-created-after-decl-inst.js",{"profile":"generatorInit","features":["async-iteration"],"asyn":true,"checks":1}],
  ["test/language/statements/generators/generator-created-after-decl-inst.js",{"profile":"generatorInit","features":["generators"],"asyn":false,"checks":1}],
]);

export const generatorEnterFor = path => known.get(path)?.profile;
export const generatorEnterProfile = p =>
  ["generatorInit","generatorFallback","generatorRealm"].includes(p);

export function generatorEnterMetadata(row, profile) {
  const plan = known.get(row.path);
  assert.ok(plan,row.path);
  assert.equal(profile,plan.profile,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],plan.features,[],["assert.js","sta.js"]],row.path);
  return plan;
}

function observe(ctx, expression) {
  return new Script(expression, { filename:"generator-entry-observation.js" })
    .runInContext(ctx,{timeout:1000});
}

export function monitorGeneratorEnter(ctx,row,profile) {
  const { path } = row;
  const { checks,asyn } = generatorEnterMetadata(row,profile);
  const delayed = profile === "generatorInit";
  const sibling = profile === "generatorRealm";
  const local = observe(ctx, asyn ? "(async function*(){}).prototype" : "(function*(){}).prototype");
  const base = Object.getPrototypeOf(local);
  const localFunctionProto = observe(ctx,"Function.prototype");
  const expectedKey = delayed ? "notSameValue" : "sameValue";
  const role = delayed ? "g" : "fn";
  const events = [];
  const hook = (obj,key) => {
    obj[key] = new Proxy(obj[key],{
      apply(target,receiver,args) {
        const e = {key,args,ok:false};
        if (key === "getPrototypeOf") e.slot = Object.getOwnPropertyDescriptor(ctx[role],"prototype");
        events.push(e);
        e.result = Reflect.apply(target,receiver,args);
        e.ok = true;
        return e.result;
      },
    });
  };
  hook(observe(ctx,"Object"),"getPrototypeOf");
  for (const key of ["sameValue","notSameValue"]) hook(ctx.assert,key);
  hook(ctx,"assert");
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(events.length,2 * checks + Number(!delayed),path);
    const f = ctx[role];
    const owner = Object.getPrototypeOf(f);
    const actualBase = owner.prototype;
    if (sibling) {
      assert.notEqual(actualBase,base,path);
      assert.notEqual(ctx.other.Function.prototype,localFunctionProto,path);
      assert.equal(Object.getPrototypeOf(owner),ctx.other.Function.prototype,path);
    } else {
      assert.equal(actualBase,base,path);
      assert.equal(Object.getPrototypeOf(owner),localFunctionProto,path);
    }
    const consume = key => {
      const e = events.shift();
      assert.equal(e.key,key,path);
      assert.equal(e.ok,true,path);
      if (key === "getPrototypeOf") {
        assert.equal(e.args.length,1,path);
        assert.deepEqual([e.slot.writable,e.slot.enumerable,e.slot.configurable],[true,false,false],path);
      } else assert.equal(e.result,undefined,path);
      return e;
    };
    let captured;
    if (delayed) {
      captured = ctx.oldPrototype;
    } else {
      const get = consume("getPrototypeOf");
      captured = get.args[0];
      assert.equal(captured,get.slot.value,path);
      assert.equal(get.result,actualBase,path);
      assert.equal(ctx.AsyncGeneratorPrototype,actualBase,path);
    }
    assert.equal(Object.getPrototypeOf(captured),actualBase,path);
    assert.notEqual(captured,actualBase,path);
    const assigned = delayed ? [null] : sibling
      ? [undefined,null,true,"str",null,0] : [undefined,null,false,"",null,1];
    const labels = ["undefined","null","a Boolean","a String","a Symbol","a Number"];
    const instances = new Set();
    for (let i=0; i<checks; i++) {
      const get = consume("getPrototypeOf");
      const instance = get.args[0];
      assert.notEqual(instance,captured,path);
      if (delayed) assert.equal(instance,ctx.it,path);
      assert.equal(Object.getPrototypeOf(instance),actualBase,path);
      instances.add(instance);
      if (i===4) assert.equal(typeof get.slot.value,"symbol",path);
      else assert.equal(get.slot.value,assigned[i],path);
      assert.equal(get.result,actualBase,path);
      const check = consume(expectedKey);
      assert.equal(check.args.length,delayed ? 2 : 3,path);
      assert.equal(check.args[0],get.result,path);
      assert.equal(check.args[1],delayed ? captured : actualBase,path);
      if (!delayed) assert.equal(check.args[2],"fn.prototype is " + labels[i],path);
    }
    assert.equal(instances.size,checks,path);
    assert.equal(events.length,0,path);
    assert.equal(f.prototype,assigned.at(-1),path);
  };
}
