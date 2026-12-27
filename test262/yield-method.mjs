import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/async-generator/yield-star-getiter-async-return-method-is-null.js",{expected:[2,true,1],arity:1}],
  ["test/language/expressions/async-generator/yield-star-getiter-async-throw-method-is-null.js",{expected:["TypeError",1,1],arity:1}],
  ["test/language/statements/async-generator/yield-star-async-from-sync-iterator-inaccessible.js",{expected:[],arity:0}],
  ["test/language/statements/async-generator/yield-star-normal-notdone-iter-value-throws.js",{expected:["token"],arity:1}],
  ["test/language/statements/async-generator/yield-star-promise-not-unwrapped.js",{expected:["innerPromise"],arity:1}],
  ["test/language/statements/async-generator/yield-star-return-missing-value-is-awaited.js",{expected:[3,true],arity:1}],
  ["test/language/statements/async-generator/yield-star-return-notdone-iter-value-throws.js",{expected:["token"],arity:1}],
  ["test/language/statements/async-generator/yield-star-throw-notdone-iter-value-throws.js",{expected:["token"],arity:1}],
]);

export const yieldMethodFor = path => cases.has(path) ? "asyncYieldMethod" : undefined;

export function yieldMethodMetadata(row) {
  const {path} = row;
  const plan = cases.get(path);
  assert.ok(plan,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes],
    ["positive",null,["async"],["sloppy","strict"],[]],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js"],path);
  assert.ok(row.features.includes("async-iteration"),path);
  return {checks:plan.expected.length};
}

const realmScript = new Script(`({
  TypeError, Symbol, Promise,
  proto: Object.getPrototypeOf(async function*(){}.constructor.prototype.prototype)
})`, {filename:"yield-method-intrinsics.js"});

export function monitorYieldMethod(ctx,path) {
  const plan = cases.get(path);
  assert.ok(plan,path);
  const realm = realmScript.runInContext(ctx,{timeout:1000});
  const events = [];
  function hook(owner,key) {
    owner[key] = new Proxy(owner[key],{
      apply(fn,receiver,args) {
        const event = {key,args};
        events.push(event);
        event.value = Reflect.apply(fn,receiver,args);
        event.ok = true;
        return event.value;
      }
    });
  }
  hook(ctx.assert,"sameValue");
  hook(ctx,"$DONE");
  return result => {
    assert.ok(types.isPromise(result),path);
    const expected = plan.expected.map(x => {
      if (x === "TypeError") {
        assert.equal(ctx.throwGets,1,path);
        assert.equal(ctx.returnGets,1,path);
        return realm.TypeError;
      }
      if (x === "token") {
        assert.ok(ctx.token && typeof ctx.token === "object",path);
        assert.deepEqual(Reflect.ownKeys(ctx.token),[],path);
        return ctx.token;
      }
      if (x === "innerPromise") {
        assert.ok(types.isPromise(ctx.innerPromise),path);
        assert.equal(Object.getPrototypeOf(ctx.innerPromise),realm.Promise.prototype,path);
        return ctx.innerPromise;
      }
      return x;
    });
    if (plan.expected.length === 3) assert.equal(ctx.returnGets,1,path);
    assert.equal(events.length,expected.length+1,path);
    expected.forEach((value,i) => {
      const event = events[i];
      assert.equal(event.key,"sameValue",path);
      assert.equal(event.ok,true,path);
      assert.equal(event.value,undefined,path);
      assert.equal(event.args[0],value,path);
      assert.equal(event.args[1],value,path);
      if (plan.expected[i] === "innerPromise") {
        assert.equal(event.args.length,3,path);
        assert.equal(event.args[2],
          "yield* should not unwrap promises from manually-implemented async iterators",path);
      } else assert.equal(event.args.length,2,path);
    });
    const done = events.at(-1);
    assert.equal(done.key,"$DONE",path);
    assert.equal(done.ok,true,path);
    assert.equal(done.args.length,plan.arity,path);
    if (plan.arity === 1) assert.equal(done.args[0],undefined,path);
    else {
      assert.equal(ctx.AsyncIteratorPrototype,realm.proto,path);
      for (const [key,configurable] of [[realm.Symbol.iterator,false],[realm.Symbol.asyncIterator,true]]) {
        const d = Object.getOwnPropertyDescriptor(realm.proto,key);
        assert.equal(typeof d.get,"function",path);
        assert.equal(d.set,undefined,path);
        assert.equal(d.enumerable,false,path);
        assert.equal(d.configurable,configurable,path);
      }
    }
  };
}
