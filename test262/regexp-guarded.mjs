import assert from "node:assert/strict";

const path = "test/staging/sm/RegExp/regress-yarr-regexp.js";
const tail = "(?:(?=g)).{2147483648,}";
const shown = "/" + tail + "/";

export const guardedSite = name => name === path;

export function guardedMetadata(row, profile) {
  assert.equal(row.path, path);
  assert.equal(profile, "regExpGuarded", path);
  assert.equal(row.sha256, "0f088d4fe12dcb7691b904555751e2e21a6082b5aafc7ff1a155c97251a13358", path);
  assert.deepEqual([row.phase, row.type, row.flags, row.features, row.includes, row.harness, row.modes],
    ["positive", null, [], [], ["compareArray.js"], ["assert.js", "sta.js", "compareArray.js"],
      ["sloppy", "strict"]], path);
}

// Check the only rendering premise, in the ordinary realm before its run.
export function requireGuardedSpelling(ctx) {
  const re = new ctx.RegExp(tail);
  assert.equal(re.source, tail, path);
  assert.equal(re.flags, "", path);
  assert.equal(ctx.String(re), shown, path);
}

// Independent second realm. Collect entrance and exit separately so
// that an exception caught by the script cannot mask an observation.
export function traceGuarded(ctx, script) {
  requireGuardedSpelling(ctx);
  const trace = [];
  const entered = [];
  const watch = (target, name, label) => {
    target[name] = new Proxy(target[name], {
      apply(fn, self, args) {
        trace.push(label);
        const call = { label, self, args: [...args] };
        entered.push(call);
        call.result = Reflect.apply(fn, self, args);
        trace.push("-" + label);
        return call.result;
      },
    });
  };
  const proto = ctx.RegExp.prototype;
  watch(proto, "test", "test");
  watch(proto, "exec", "exec");
  watch(proto, "toString", "print");
  watch(ctx.String.prototype, "match", "match");
  watch(ctx.assert, "sameValue", "same");
  watch(ctx.assert, "compareArray", "array");
  assert.equal(script.runInContext(ctx, { timeout: 1200 }), undefined, path);
  assert.deepEqual(trace, [
    ...Array(7).fill(["exec", "-exec", "array", "-array"]).flat(),
    ...Array(3).fill(["test", "exec", "-exec", "-test", "same", "-same"]).flat(),
    "match", "exec", "-exec", "-match", "same", "-same",
    "print", "-print", "match", "exec", "-exec", "-match", "same", "-same",
  ], path);
  const calls = label => entered.filter(c => c.label === label);
  const runs = calls("exec");
  const [first, last] = calls("match");
  const [display] = calls("print");
  assert.equal(display.self.source, tail, path);
  assert.equal(display.self.flags, "", path);
  assert.equal(display.result, shown, path);
  assert.equal(first.self, "", path);
  assert.equal(last.self, "", path);
  assert.equal(first.args[0], runs[10].self, path);
  assert.deepEqual(last.args, [display.result], path);
  assert.notEqual(display.self, runs[11].self, path);
  assert.equal(new Set(runs.map(c => c.self)).size, 10, path);
  for (const [i, run] of runs.entries()) {
    assert.equal(run.self.lastIndex, 0, path);
    if (i < 3) assert.equal(run.self, ctx.gcgcz, path);
    if (i < 7) {
      assert.equal(run.result, calls("array")[i].args[1], path);
      assert(Array.isArray(run.result), path);
    } else {
      assert.equal(run.result, null, path);
      assert.deepEqual(run.args, [i < 10 ? "1" : ""], path);
      const outer = i < 10 ? calls("test")[i - 7] : calls("match")[i - 10];
      if (i < 10) assert.equal(outer.self, run.self, path);
      const expected = i < 10 ? false : null;
      assert.equal(outer.result, expected, path);
      assert.deepEqual(calls("same")[i - 7].args, [expected, expected], path);
    }
  }
}
