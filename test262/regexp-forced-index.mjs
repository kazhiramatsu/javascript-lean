import assert from "node:assert/strict";
import { Script } from "node:vm";

const path = "test/built-ins/RegExp/prototype/Symbol.replace/coerce-lastindex.js";
const large = 18014398509481984;
const advanced = 9007199254740992;

export const forcedIndexSite = name => name === path;

export function forcedIndexMetadata(row, profile) {
  assert.equal(row.path, path);
  assert.equal(profile, "regExpForcedIndex", path);
  assert.equal(row.sha256, "219cf1022db896ffc88441c3bcbd1068506c78194ab88dde5336bbaa60c60e3a", path);
  assert.deepEqual([row.phase, row.type, row.flags, row.features, row.includes, row.harness, row.modes],
    ["positive", null, [], ["Symbol.replace"], [], ["assert.js", "sta.js"], ["sloppy", "strict"]], path);
}

// Run this before the ordinary Script, with its own realm's intrinsics.
export function requireForcedPowers(ctx) {
  const values = new Script("[Math.pow(2,54),Math.pow(2,53)]").runInContext(ctx, { timeout: 1000 });
  assert.deepEqual([...values], [large, advanced], path);
}

// Replay in a fresh realm. The two wrappers are installed only after the
// Script has created both functions. Keep the ordinary run independent.
export function traceForcedIndex(ctx, script) {
  requireForcedPowers(ctx);
  const trace = [];
  const watch = (object, key, apply) => {
    object[key] = new Proxy(object[key], { apply });
  };
  watch(ctx.Math, "pow", (fn, self, args) => {
    const first = trace.length === 3;
    trace.push(first ? "high" : "expected");
    assert.equal(self, ctx.Math, path);
    assert.deepEqual([...args], [2, first ? 54 : 53], path);
    const value = Reflect.apply(fn, self, args);
    assert.equal(value, first ? large : advanced, path);
    return value;
  });
  watch(ctx.RegExp.prototype, Symbol.replace, (fn, self, args) => {
    trace.push("replace");
    assert.equal(self, ctx.r, path);
    assert.deepEqual([...args], ["", ""], path);
    assert.equal(ctx.execWasCalled, false, path);
    assert.equal(self.lastIndex, 0, path);
    assert.equal(self.flags, "g", path);
    assert.equal(Object.hasOwn(self, "exec"), true, path);
    assert.equal(Object.hasOwn(ctx.coercibleIndex, "valueOf"), true, path);
    watch(self, "exec", (exec, receiver, params) => {
      const first = trace.length === 1;
      trace.push(first ? "first" : "last");
      assert.equal(receiver, self, path);
      assert.deepEqual([...params], [""], path);
      assert.equal(ctx.execWasCalled, !first, path);
      assert.equal(self.lastIndex, first ? 0 : advanced, path);
      const result = Reflect.apply(exec, receiver, params);
      assert.equal(result, first ? ctx.result : null, path);
      if (first) assert.deepEqual([result.length, result.index, result[0]], [1, 0, ""], path);
      assert.equal(self.lastIndex, first ? ctx.coercibleIndex : advanced, path);
      assert.equal(ctx.execWasCalled, true, path);
      return result;
    });
    watch(ctx.coercibleIndex, "valueOf", (valueOf, receiver, params) => {
      trace.push("convert");
      assert.equal(receiver, ctx.coercibleIndex, path);
      assert.equal(self.lastIndex, receiver, path);
      assert.deepEqual([...params], [], path);
      const value = Reflect.apply(valueOf, receiver, params);
      assert.equal(value, large, path);
      return value;
    });
    const result = Reflect.apply(fn, self, args);
    assert.equal(result, "", path);
    assert.equal(self.lastIndex, advanced, path);
    return result;
  });
  watch(ctx.assert, "sameValue", (fn, self, args) => {
    const first = trace.length === 5;
    trace.push(first ? "text" : "index");
    const expected = first ? "" : advanced;
    assert.deepEqual([...args], [expected, expected], path);
    return Reflect.apply(fn, self, args);
  });
  assert.equal(script.runInContext(ctx, { timeout: 1100 }), undefined, path);
  assert.deepEqual(trace, ["replace", "first", "convert", "high", "last", "text", "expected", "index"], path);
  assert.equal(ctx.r.lastIndex, advanced, path);
}
