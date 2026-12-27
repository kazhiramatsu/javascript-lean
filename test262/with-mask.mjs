import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/arrow-function/unscopables-with-in-nested-fn.js",{profile:"withMaskSloppy",checks:8}],
  ["test/language/expressions/arrow-function/unscopables-with.js",{profile:"withMaskSloppy",checks:6}],
  ["test/language/expressions/async-arrow-function/unscopables-with-in-nested-fn.js",{profile:"asyncWithMaskSloppy",checks:8}],
  ["test/language/expressions/async-arrow-function/unscopables-with.js",{profile:"asyncWithMaskSloppy",checks:6}],
  ["test/language/expressions/async-function/named-unscopables-with-in-nested-fn.js",{profile:"asyncWithMaskSloppy",checks:8}],
  ["test/language/expressions/async-function/named-unscopables-with.js",{profile:"asyncWithMaskSloppy",checks:6}],
  ["test/language/expressions/async-function/nameless-unscopables-with-in-nested-fn.js",{profile:"asyncWithMaskSloppy",checks:8}],
  ["test/language/expressions/async-function/nameless-unscopables-with.js",{profile:"asyncWithMaskSloppy",checks:6}],
  ["test/language/expressions/async-generator/named-unscopables-with-in-nested-fn.js",{profile:"asyncWithMaskSloppy",checks:8}],
  ["test/language/expressions/async-generator/named-unscopables-with.js",{profile:"asyncWithMaskSloppy",checks:6}],
  ["test/language/expressions/async-generator/unscopables-with-in-nested-fn.js",{profile:"asyncWithMaskSloppy",checks:8}],
  ["test/language/expressions/async-generator/unscopables-with.js",{profile:"asyncWithMaskSloppy",checks:6}],
  ["test/language/expressions/function/unscopables-with-in-nested-fn.js",{profile:"withMaskSloppy",checks:8}],
  ["test/language/expressions/function/unscopables-with.js",{profile:"withMaskSloppy",checks:6}],
  ["test/language/expressions/generators/unscopables-with-in-nested-fn.js",{profile:"withMaskSloppy",checks:8}],
  ["test/language/expressions/generators/unscopables-with.js",{profile:"withMaskSloppy",checks:6}],
  ["test/language/statements/async-function/unscopables-with-in-nested-fn.js",{profile:"asyncWithMaskSloppy",checks:8}],
  ["test/language/statements/async-function/unscopables-with.js",{profile:"asyncWithMaskSloppy",checks:6}],
  ["test/language/statements/async-generator/unscopables-with-in-nested-fn.js",{profile:"asyncWithMaskSloppy",checks:8}],
  ["test/language/statements/async-generator/unscopables-with.js",{profile:"asyncWithMaskSloppy",checks:6}],
  ["test/language/statements/function/unscopables-with-in-nested-fn.js",{profile:"withMaskSloppy",checks:8}],
  ["test/language/statements/function/unscopables-with.js",{profile:"withMaskSloppy",checks:6}],
  ["test/language/statements/generators/unscopables-with-in-nested-fn.js",{profile:"withMaskSloppy",checks:8}],
  ["test/language/statements/generators/unscopables-with.js",{profile:"withMaskSloppy",checks:6}],
]);

export const withMaskFor = path => cases.get(path)?.profile;

export const withMaskProfile = p => p === "withMaskSloppy" || p === "asyncWithMaskSloppy";

export function withMaskMetadata(row,profile) {
  const {path} = row;
  const plan = cases.get(path);
  assert.ok(plan,path);
  assert.equal(profile,plan.profile,path);
  const asynchronous = profile === "asyncWithMaskSloppy";
  const flags = asynchronous ? ["generated","noStrict","async"] : ["generated","noStrict"];
  assert.deepEqual([row.phase,row.type,row.modes,row.includes,row.flags],
    ["positive",null,["sloppy"],[],flags],path);
  assert.deepEqual(row.harness,asynchronous
    ? ["assert.js","sta.js","doneprintHandle.js"] : ["assert.js","sta.js"],path);
  return {...plan,asynchronous};
}

const before = new Script(`!("v" in globalThis || "count" in globalThis ||
  "callCount" in globalThis || Symbol.unscopables in globalThis)`,{filename:"with-mask-before.js"});
const after = new Script(`(() => {
  const desc = Object.getOwnPropertyDescriptor(globalThis,Symbol.unscopables);
  const mask = desc.value;
  const cell = Object.getOwnPropertyDescriptor(mask,"v");
  return count === 6 && !("count" in globalThis) && callCount === 1 &&
    globalThis.callCount === 1 && v === 1 && globalThis.v === 1 &&
    desc.writable && desc.enumerable && desc.configurable &&
    Object.getPrototypeOf(mask) === Object.prototype &&
    Reflect.ownKeys(mask).length === 1 && cell.value === true &&
    cell.writable && cell.enumerable && cell.configurable;
})()`,{filename:"with-mask-after.js"});

export function monitorWithMask(ctx,path,plan) {
  const supplied = cases.get(path);
  assert.ok(supplied,path);
  assert.equal(plan.profile,supplied.profile,path);
  assert.equal(plan.checks,supplied.checks,path);
  assert.equal(plan.asynchronous,plan.profile === "asyncWithMaskSloppy",path);
  assert.equal(before.runInContext(ctx,{timeout:1000}),true,path);
  const events = [];
  function hook(owner,key) {
    const method = owner[key];
    owner[key] = new Proxy(method,{
      apply(fn,receiver,args) {
        const event = {key,args,ok:false};
        events.push(event);
        event.result = Reflect.apply(fn,receiver,args);
        event.ok = true;
        return event.result;
      }
    });
  }
  hook(ctx.assert,"sameValue");
  if (plan.asynchronous) hook(ctx,"$DONE");
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(after.runInContext(ctx,{timeout:1000}),true,path);
    const body = plan.checks === 8 ? [1,10,20,1,1,1] : [undefined,10,20,1];
    const expected = body.concat(plan.asynchronous ? [6,1] : [1,6]);
    assert.equal(events.length,expected.length + Number(plan.asynchronous),path);
    expected.forEach((value,i) => {
      const event = events[i];
      assert.equal(event.key,"sameValue",path);
      assert.equal(event.ok,true,path);
      assert.equal(event.result,undefined,path);
      assert.equal(event.args[0],value,path);
      assert.equal(event.args[1],value,path);
    });
    if (plan.asynchronous) {
      const final = events.at(-1);
      assert.equal(final.key,"$DONE",path);
      assert.equal(final.ok,true,path);
      assert.equal(final.args.length,1,path);
      assert.equal(final.args[0],undefined,path);
    }
  };
}
