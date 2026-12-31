import assert from "node:assert/strict";

const get = "test/annexB/built-ins/Date/prototype/getYear/nan.js";
const set = "test/annexB/built-ins/Date/prototype/setYear/this-time-nan.js";
const hashes = new Map([
  [get, "5b72bde1152415c3a3dfc30f1fa530b61891e14d4869c7790e63b5811dd2e2b8"],
  [set, "628804bdb5f2a832f9f0612fd46cb82fef7dd0e9122f0d2fdf55cb9ff8579e01"],
]);
const objectText = "[object Object]";

export const annexDateObjectSite = name => hashes.has(name);

export function annexDateObjectMetadata(row, profile) {
  const path = row.path;
  assert(hashes.has(path), path);
  assert.equal(profile, "annexDateObject", path);
  assert.equal(row.sha256, hashes.get(path), path);
  assert.deepEqual([row.phase, row.type, row.flags, row.features, row.includes, row.harness, row.modes],
    ["positive", null, [], [], [], ["assert.js", "sta.js"], ["sloppy", "strict"]], path);
}

// Use the input's own realm. This string is outside the Date Time
// String Format. Do not infer its host-dependent result from UTC.
export function requireAnnexObjectDate(ctx) {
  assert.equal(process.env.TZ, "UTC");
  const sample = new ctx.Object();
  assert.equal(sample.valueOf(), sample);
  assert.equal(sample.toString(), objectText);
  assert.equal(new ctx.Date(0).getTimezoneOffset(), 0);
  assert.equal(ctx.Date.parse(objectText), NaN);
  assert.equal(new ctx.Date(sample).getTime(), NaN);
  assert.equal(typeof ctx.Date.prototype.getYear, "function");
  assert.equal(typeof ctx.Date.prototype.setYear, "function");
}

// Replay separately in a fresh realm to validate conversion order
// and distinguish the independent expected Date from the subject.
export function traceAnnexObjectDate(ctx, script, path) {
  assert(hashes.has(path), path);
  requireAnnexObjectDate(ctx);
  const log = [];
  const watch = (owner, key, site) => {
    owner[key] = new Proxy(owner[key], {
      apply(fn, self, args) {
        const event = { self, site, args: [...args] };
        log.push(event);
        event.result = Reflect.apply(fn, self, args);
        return event.result;
      },
    });
  };
  const proto = ctx.Date.prototype;
  watch(ctx.Object.prototype, "valueOf", "first");
  watch(ctx.Object.prototype, "toString", "second");
  watch(proto, "getYear", "read");
  watch(proto, "setYear", "write");
  watch(proto, "valueOf", "stored");
  watch(ctx.assert, "sameValue", "compare");
  assert.equal(script.runInContext(ctx, { timeout: 1100 }), undefined, path);
  const reading = path === get;
  assert.deepEqual(log.map(c => c.site), reading
    ? ["first", "second", "read", "compare"]
    : ["first", "second", "stored", "write", "compare", "stored", "compare"], path);
  const arg = log[0].self;
  assert.equal(Object.getPrototypeOf(arg), ctx.Object.prototype, path);
  assert.deepEqual(Reflect.ownKeys(arg), [], path);
  assert.equal(log[0].result, arg, path);
  assert.equal(log[1].self, arg, path);
  assert.equal(log[1].result, objectText, path);
  assert.notEqual(ctx.date, arg, path);
  if (reading) {
    assert.equal(ctx.date.getTime(), NaN, path);
    assert.equal(log[2].self, ctx.date, path);
    assert.equal(log[2].result, NaN, path);
    assert.deepEqual(log[3].args, [NaN, NaN], path);
  } else {
    const expected = 31536000000;
    assert.equal(ctx.expected, expected, path);
    assert.notEqual(log[2].self, ctx.date, path);
    assert.equal(log[2].result, expected, path);
    assert.deepEqual(log[3].args, [71], path);
    for (const at of [3, 5]) {
      assert.equal(log[at].self, ctx.date, path);
      assert.equal(log[at].result, expected, path);
      assert.deepEqual(log[at + 1].args.slice(0, 2), [expected, expected], path);
    }
    assert.equal(ctx.date.getTime(), expected, path);
  }
}
