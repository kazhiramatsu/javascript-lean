import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/async-function/expression-returns-promise.js",{"profile":"activationImmediate","form":"instance","checks":1,"arity":-1,"modes":["sloppy","strict"],"flags":[],"includes":[]}],
  ["test/language/statements/async-function/declaration-returns-promise.js",{"profile":"activationImmediate","form":"instance","checks":1,"arity":-1,"modes":["sloppy","strict"],"flags":[],"includes":[]}],
  ["test/language/statements/async-function/evaluation-default-that-throws.js",{"profile":"asyncActivation","form":"default","checks":0,"arity":0,"modes":["sloppy","strict"],"flags":["async"],"includes":[]}],
  ["test/language/statements/async-function/evaluation-mapped-arguments.js",{"profile":"asyncActivationSloppy","form":"mapped","checks":2,"arity":1,"modes":["sloppy"],"flags":["noStrict","async"],"includes":[]}],
  ["test/language/statements/async-function/evaluation-this-value-global.js",{"profile":"asyncActivationHelper","form":"global","checks":1,"arity":0,"modes":["sloppy"],"flags":["noStrict","async"],"includes":["asyncHelpers.js"]}],
  ["test/language/statements/async-function/evaluation-this-value-passed.js",{"profile":"asyncActivation","form":"passed","checks":1,"arity":1,"modes":["sloppy","strict"],"flags":["async"],"includes":[]}],
  ["test/language/statements/async-function/evaluation-unmapped-arguments.js",{"profile":"asyncActivation","form":"unmapped","checks":2,"arity":1,"modes":["sloppy","strict"],"flags":["async"],"includes":[]}],
]);

export const activationFor = path => cases.get(path)?.profile;
export const activationProfile = profile =>
  ["activationImmediate","asyncActivation","asyncActivationSloppy","asyncActivationHelper"].includes(profile);

export function activationMetadata(row,profile) {
  const { path } = row;
  const plan = cases.get(path);
  assert.ok(plan,path);
  assert.equal(profile,plan.profile,path);
  const asynchronous = plan.flags.includes("async");
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.includes],
    ["positive",null,plan.modes,plan.flags,plan.includes], path);
  assert.deepEqual(row.harness,["assert.js","sta.js",...(asynchronous ? ["doneprintHandle.js"] : []),
    ...plan.includes],path);
  return plan;
}

function observe(ctx, expression) {
  return new Script(expression,{ filename:"activation-observation.js" })
    .runInContext(ctx,{ timeout:1000 });
}

export function monitorActivation(ctx,path,plan) {
  const known = cases.get(path);
  assert.ok(known,path);
  assert.deepEqual(plan,known,path);
  const { form, checks, arity } = plan;
  const intrinsic = observe(ctx,"Promise.prototype");
  const events = [];
  function hook(owner,key) {
    owner[key] = new Proxy(owner[key], {
      apply(fn, receiver, args) {
        const event = { key, args, ok:false };
        events.push(event);
        event.result = Reflect.apply(fn,receiver,args);
        event.ok = true;
        return event.result;
      }
    });
  }
  hook(ctx.assert,"sameValue");
  hook(ctx,"assert");
  if (arity >= 0) hook(ctx,"$DONE");

  return result => {
    assert.equal(events.length,checks + Number(arity >= 0),path);
    const requirePromise = value => {
      assert.ok(types.isPromise(value),path);
      assert.equal(Object.getPrototypeOf(value),intrinsic,path);
    };
    if (form === "instance") {
      assert.equal(result,undefined,path);
      requirePromise(observe(ctx,"p"));
    } else if (form === "global") {
      assert.equal(result,undefined,path);
      assert.equal(observe(ctx,"glob === globalThis"),true,path);
    } else {
      requirePromise(result);
    }
    if (form === "passed") {
      assert.equal(observe(ctx,"Object.getPrototypeOf(obj) === Object.prototype"),true,path);
      assert.deepEqual(Reflect.ownKeys(observe(ctx,"obj")),[],path);
    }
    const expect = {
      instance:[true], mapped:[2,3], unmapped:[1,2], default:[]
    }[form] ?? [observe(ctx,form === "global" ? "globalThis" : "obj")];
    assert.equal(expect.length,checks,path);
    expect.forEach((v,i) => {
      const e = events[i];
      assert.equal(e.key,form === "instance" ? "assert" : "sameValue",path);
      assert.equal(e.args.length,2,path);
      assert.equal(e.args[0],v,path);
      assert.equal(e.args[1],form === "instance" ? "async functions return promise instances" : v,path);
    });
    if (arity >= 0) {
      const e = events.at(-1);
      assert.equal(e.key,"$DONE",path);
      assert.equal(e.args.length,arity,path);
      if (arity === 1) assert.equal(e.args[0],undefined,path);
    }
    for (const e of events) {
      assert.equal(e.ok,true,path);
      assert.equal(e.result,undefined,path);
    }
  };
}
