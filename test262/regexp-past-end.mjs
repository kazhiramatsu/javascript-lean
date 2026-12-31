import assert from "node:assert/strict";
import { Script } from "node:vm";

const path = "test/built-ins/RegExp/prototype/exec/failure-lastindex-set.js";
const power = 4294967296;
const expected = [
  Infinity, Number.MAX_VALUE, Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER - 1,
  power + 4, power + 3, power + 2, power + 1, power, power - 1, 5,
];
const names = ["global", "sticky", "global sticky"];

export const pastEndSite = name => name === path;

export function pastEndMetadata(row, profile) {
  assert.equal(row.path, path);
  assert.equal(profile, "regExpPastEnd", path);
  assert.equal(row.sha256, "97a6fda8f1ee8576b97e1ce9cdd6e07fca84bc545c4eaff0f65d3954aa627ff0", path);
  assert.deepEqual([row.phase, row.type, row.flags, row.features, row.includes, row.harness, row.modes],
    ["positive", null, [], ["exponentiation"], [], ["assert.js", "sta.js"], ["sloppy", "strict"]], path);
}

export function requirePastPower(ctx) {
  assert.equal(new Script("2 ** 32").runInContext(ctx, { timeout: 1000 }), power, path);
}

export function tracePastEnd(ctx, script) {
  requirePastPower(ctx);
  let calls = 0, checks = 0;
  const receivers = () => [ctx.R_g, ctx.R_y, ctx.R_gy];
  const cursors = () => receivers().map(r => r.lastIndex);
  ctx.RegExp.prototype.exec = new Proxy(ctx.RegExp.prototype.exec, {
    apply(fn, self, args) {
      const site = calls % 3, row = Math.floor(calls / 3);
      assert.equal(checks, 6 * row + site, path);
      assert.equal(ctx.i, row, path);
      assert.equal(self, receivers()[site], path);
      assert.deepEqual([...args], [ctx.S], path);
      const before = expected[row];
      assert.equal(ctx.lastIndex, before, path);
      assert.deepEqual(cursors(), [0, 1, 2].map(k => k < site ? 0 : before), path);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, null, path);
      assert.deepEqual(cursors(), [0, 1, 2].map(k => k <= site ? 0 : before), path);
      calls++;
      return result;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      const position = checks % 6, row = Math.floor(checks / 6);
      assert.equal(calls, 3 * row + Math.min(position + 1, 3), path);
      const cursor = expected[row], value = position < 3 ? null : 0;
      assert.equal(ctx.i, row, path);
      assert.equal(ctx.lastIndex, cursor, path);
      const label = names[position % 3] + " RegExp instance ";
      const body = position < 3
        ? "must fail to match against '" + ctx.S + "' at lastIndex " + cursor
        : "lastIndex must be reset after " + cursor + " exceeds string length";
      assert.deepEqual([...args], [value, value, label + body], path);
      checks++;
      return Reflect.apply(fn, self, args);
    },
  });
  assert.equal(script.runInContext(ctx, { timeout: 1100 }), undefined, path);
  assert.deepEqual([calls, checks, ctx.i], [33, 66, 11], path);
  assert.equal(ctx.S, "test", path);
  assert.deepEqual([...ctx.bigLastIndexes], expected, path);
  assert.equal(new Set(receivers()).size, 3, path);
  assert.deepEqual(receivers().map(r => r.flags), ["g", "y", "gy"], path);
  assert.deepEqual(cursors(), [0, 0, 0], path);
}
