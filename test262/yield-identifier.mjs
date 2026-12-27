import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/async-generator/named-yield-identifier-non-strict.js",{profile:"asyncYieldIdentifierSloppy",spread:false,checks:5}],
  ["test/language/expressions/async-generator/named-yield-identifier-spread-non-strict.js",{profile:"asyncYieldIdentifierSloppy",spread:true,checks:10}],
  ["test/language/expressions/async-generator/yield-identifier-non-strict.js",{profile:"asyncYieldIdentifierSloppy",spread:false,checks:5}],
  ["test/language/expressions/async-generator/yield-identifier-spread-non-strict.js",{profile:"asyncYieldIdentifierSloppy",spread:true,checks:10}],
  ["test/language/expressions/generators/named-yield-identifier-non-strict.js",{profile:"yieldIdentifierSloppy",spread:false,checks:5}],
  ["test/language/expressions/generators/named-yield-identifier-spread-non-strict.js",{profile:"yieldIdentifierSloppy",spread:true,checks:10}],
  ["test/language/expressions/generators/yield-identifier-non-strict.js",{profile:"yieldIdentifierSloppy",spread:false,checks:5}],
  ["test/language/expressions/generators/yield-identifier-spread-non-strict.js",{profile:"yieldIdentifierSloppy",spread:true,checks:10}],
  ["test/language/expressions/object/method-definition/async-gen-yield-identifier-non-strict.js",{profile:"asyncYieldIdentifierSloppy",spread:false,checks:5}],
  ["test/language/expressions/object/method-definition/async-gen-yield-identifier-spread-non-strict.js",{profile:"asyncYieldIdentifierSloppy",spread:true,checks:10}],
  ["test/language/expressions/object/method-definition/gen-yield-identifier-non-strict.js",{profile:"yieldIdentifierSloppy",spread:false,checks:5}],
  ["test/language/expressions/object/method-definition/gen-yield-identifier-spread-non-strict.js",{profile:"yieldIdentifierSloppy",spread:true,checks:10}],
  ["test/language/statements/async-generator/yield-identifier-non-strict.js",{profile:"asyncYieldIdentifierSloppy",spread:false,checks:5}],
  ["test/language/statements/async-generator/yield-identifier-spread-non-strict.js",{profile:"asyncYieldIdentifierSloppy",spread:true,checks:10}],
  ["test/language/statements/generators/yield-identifier-non-strict.js",{profile:"yieldIdentifierSloppy",spread:false,checks:5}],
  ["test/language/statements/generators/yield-identifier-spread-non-strict.js",{profile:"yieldIdentifierSloppy",spread:true,checks:10}],
]);

export const yieldIdentifierFor = path => cases.get(path)?.profile;
export const yieldIdentifierProfile = p =>
  p === "yieldIdentifierSloppy" || p === "asyncYieldIdentifierSloppy";

export function yieldIdentifierMetadata(row, profile) {
  const { path } = row;
  const plan = cases.get(path);
  assert.ok(plan, path);
  assert.equal(profile, plan.profile, path);
  const asynchronous = profile === "asyncYieldIdentifierSloppy";
  const flags = asynchronous ? ["generated","noStrict","async"] : ["generated","noStrict"];
  assert.deepEqual([row.phase,row.type,row.modes,row.includes,row.flags],
    ["positive",null,["sloppy"],[],flags], path);
  assert.deepEqual(row.harness, asynchronous
    ? ["assert.js","sta.js","doneprintHandle.js"] : ["assert.js","sta.js"], path);
  return {...plan,asynchronous};
}

function observe(ctx, expression) {
  return new Script(expression, { filename: "yield-identifier-observation.js" })
    .runInContext(ctx, { timeout: 1000 });
}

export function monitorYieldIdentifier(ctx, path, plan) {
  const actual = cases.get(path);
  assert.ok(actual, path);
  assert.deepEqual(plan, {...actual,asynchronous:actual.profile === "asyncYieldIdentifierSloppy"}, path);
  const {spread,asynchronous} = plan;
  assert.equal(observe(ctx,
    '!("yield" in globalThis || "callCount" in globalThis || "arg" in globalThis)'), true, path);
  const events = [];
  let copied;
  let copies = 0;
  if (spread) {
    const realm = observe(ctx, "Object");
    realm.keys = new Proxy(realm.keys, {
      apply(fn, receiver, args) {
        copies++;
        copied = args[0];
        return Reflect.apply(fn, receiver, args);
      }
    });
  }
  function hook(owner, key) {
    owner[key] = new Proxy(owner[key], {
      apply(fn, receiver, args) {
        const event = {key,args,ok:false};
        events.push(event);
        event.result = Reflect.apply(fn,receiver,args);
        event.ok = true;
        return event.result;
      }
    });
  }
  hook(ctx.assert,"sameValue");
  hook(ctx,"assert");
  if (asynchronous) hook(ctx,"$DONE");

  return result => {
    assert.equal(result,undefined,path);
    assert.equal(observe(ctx, 'callCount === 1 && !("yield" in globalThis || "arg" in globalThis)'),
      true,path);
    const expected = spread
      ? (asynchronous ? [1,false,10,20,30,1,2,42,5,true] : [false,10,20,30,1,2,42,true,5,1])
      : (asynchronous ? [1,false,undefined,true,43] : [false,undefined,true,43,1]);
    assert.equal(events.length,plan.checks + Number(asynchronous),path);
    expected.forEach((value,i) => {
      const bare = spread && i === (asynchronous ? 9 : 7);
      const event = events[i];
      assert.equal(event.key,bare ? "assert" : "sameValue",path);
      assert.equal(event.ok,true,path);
      assert.equal(event.result,undefined,path);
      assert.equal(event.args.length,2,path);
      assert.equal(event.args[0],value,path);
      assert.equal(event.args[1],bare ? "s is an own property" : value,path);
    });
    if (asynchronous) {
      const event = events.at(-1);
      assert.equal(event.key,"$DONE",path);
      assert.equal(event.ok,true,path);
      assert.equal(event.args.length,1,path);
      assert.equal(event.args[0],undefined,path);
    }
    if (spread) {
      assert.equal(copies,1,path);
      const s = observe(ctx,"s");
      assert.equal(typeof s,"symbol",path);
      const keys = ["x","a","b","y","z",s];
      assert.deepEqual(Reflect.ownKeys(copied),keys,path);
      const expectedFields = [10,1,2,20,30,42];
      keys.forEach((key,i) => {
        const desc = Object.getOwnPropertyDescriptor(copied,key);
        assert.deepEqual(desc, {
          value:expectedFields[i],writable:true,enumerable:true,configurable:true
        },path);
      });
      if (!asynchronous) assert.equal(observe(ctx,"value"),copied,path);
    }
  };
}
