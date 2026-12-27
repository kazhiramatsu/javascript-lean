import assert from "node:assert/strict";
import { types } from "node:util";

const traces = new Map([
  ["test/language/statements/async-generator/return-undefined-implicit-and-explicit.js",["tick 1","g1 ret","g2 ret","tick 2","g3 ret","g4 ret"]],
  ["test/language/statements/async-generator/yield-return-then-getter-ticks.js",["start","tick 1","get then","tick 2"]],
  ["test/language/statements/async-generator/yield-star-return-then-getter-ticks.js",["start","tick 1","get then","tick 2","get return","get then","tick 3"]],
]);

export const yieldTicksFor = path => traces.has(path) ? "asyncYieldTicks" : undefined;

export function yieldTicksMetadata(row) {
  assert.ok(traces.has(row.path), row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes],
    ["positive",null,["async"],["sloppy","strict"],["compareArray.js"]], row.path);
  assert.deepEqual(row.harness,
    ["assert.js","sta.js","doneprintHandle.js","compareArray.js"], row.path);
  assert.ok(row.features.includes("async-iteration"), row.path);
}

export function monitorYieldTicks(ctx, path) {
  const expected = traces.get(path);
  assert.ok(expected, path);
  const message = expected[0] === "tick 1" ? "Ticks for implicit and explicit return undefined"
    : "Ticks for return with thenable getter";
  const events = [];
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray, {
    apply(fn, receiver, args) {
      const record = {key:"compareArray",args,actual:Array.from(args[0]),expected:Array.from(args[1])};
      events.push(record);
      record.result = Reflect.apply(fn,receiver,args);
      record.ok = true;
      return record.result;
    }
  });
  ctx.$DONE = new Proxy(ctx.$DONE, {
    apply(fn, receiver, args) {
      const record = {key:"$DONE",args};
      events.push(record);
      const result = Reflect.apply(fn,receiver,args);
      record.ok = true;
      return result;
    }
  });
  return result => {
    assert.ok(types.isPromise(result), path);
    assert.deepEqual(events.map(x => x.key), ["compareArray","$DONE"], path);
    const [comparison,done] = events;
    assert.equal(comparison.ok,true,path);
    assert.equal(comparison.result,undefined,path);
    assert.equal(comparison.args.length,3,path);
    assert.equal(comparison.args[0],ctx.actual,path);
    assert.equal(comparison.args[1],ctx.expected,path);
    assert.notEqual(ctx.actual,ctx.expected,path);
    assert.equal(comparison.args[2],message,path);
    assert.deepEqual(comparison.actual,expected,path);
    assert.deepEqual(comparison.expected,expected,path);
    assert.deepEqual(Array.from(ctx.actual),expected,path);
    assert.deepEqual(Array.from(ctx.expected),expected,path);
    assert.equal(done.ok,true,path);
    assert.equal(done.args.length,1,path);
    assert.equal(done.args[0],undefined,path);
  };
}
