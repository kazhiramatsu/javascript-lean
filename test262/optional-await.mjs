import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const pathName = "test/language/expressions/optional-chaining/iteration-statement-for-await-of.js";
const digest = "012adbf7d5444b6fa260e2d23bb91fcafbf4a62613c75c08b0517d2c5f8ac575";

export function optionalAwaitMetadata(row,source) {
  const {path} = row;
  assert.equal(path,pathName);
  assert.equal(row.sha256,digest,path);
  if (source !== undefined) assert.equal(createHash("sha256").update(source).digest("hex"),digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,["async"],["asyncHelpers.js"],["sloppy","strict"],
      ["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"]],path);
}

export function monitorOptionalAwait(ctx,path) {
  assert.equal(path,pathName);
  const events = [];
  for (const [obj,name] of [[ctx,"asyncTest"],[ctx.assert,"sameValue"],[ctx,"$DONE"]]) {
    const fn = obj[name];
    assert.equal(typeof fn,"function",path);
    obj[name] = new Proxy(fn,{
      apply(original,receiver,args) {
        const slot = {name,args};
        events.push(slot);
        slot.result = Reflect.apply(original,receiver,args);
        slot.ok = true;
        return slot.result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual(events.map(e=>[e.name,e.args.length,e.ok]),
      [["asyncTest",1,true],["sameValue",2,true],["$DONE",0,true]],path);
    assert.equal(events[0].args[0],ctx.checkAssertions,path);
    assert.equal(events[0].result,undefined,path);
    // Proxy argument arrays can have the Script realm's prototype.
    // The call contract observes arity and the two values.
    assert.equal(events[1].args[0],3,path);
    assert.equal(events[1].args[1],3,path);
    const ok = new Script(`(() => {
      const desc = Object.getOwnPropertyDescriptor(obj, "iterable");
      const fn = Object.getOwnPropertyDescriptor(desc.value, Symbol.asyncIterator);
      return desc.writable && desc.enumerable && desc.configurable &&
        fn.writable && fn.enumerable && fn.configurable &&
        typeof fn.value === "function" && fn.value.length === 0;
    })()`,{filename:"async-optional-inspection.js"}).runInContext(ctx,{timeout:1000});
    assert.equal(ok,true,path);
  };
}
