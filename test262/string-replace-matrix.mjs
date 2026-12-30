// The unmodified Script must finish first. The second fresh realm
// observes the same source, with no other Script in its child realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

export const stringReplaceMatrixPath = "test/staging/sm/String/replaceAll.js";
const digest = "51ed020e79cc0b94b508f20ce4a3d4fe6edb497ae4999625d87fa41682dbdd31";

export function validateStringReplaceMatrix(row) {
  const { path } = row;
  assert.equal(path, stringReplaceMatrixPath);
  assert.equal(row.sha256, digest, path);
  assert.deepEqual([row.phase, row.type, row.flags, row.modes, row.features, row.includes, row.harness],
    ["positive", null, [], ["sloppy", "strict"], [], [], ["assert.js", "sta.js"]], path);
}

const keys = ["$$", "$$-$$", "$&", "$&-$&", "$`", "$`-$`", "$'", "$'-$'", "A", "A-B", ""];
const widths = [4, 6, 5, 14, 14];
const callsPerRow = [0, 0, 11, 17, 17];
const fresh = () => scriptContext({ codeGeneration: { strings: false, wasm: false } });

function intercept(host, key, apply) {
  host[key] = new Proxy(host[key], { apply });
}

function trace(ctx, path) {
  const proto = ctx.String.prototype;
  const functions = new Map(), guestCalls = [], hitCounts = new Map();
  const freshReceivers = new Set();
  let entries = 0, ordinary = 0, thrown = 0, caught = 0, local = 0;
  let replace = 0, replaceAll = 0, substring = 0, strict = 0, arrows = 0;
  let originalTable, shared, current, completed = 0, cells = 0;

  function groupDone() {
    assert.equal(current, undefined, path);
    if (!entries) return;
    assert.equal(completed, widths[entries-1] * keys.length, path);
    for (const key of keys) assert.equal(hitCounts.get(key), callsPerRow[entries-1], path);
  }
  intercept(ctx.Object, "entries", (fn, self, args) => {
    groupDone();
    assert.ok(entries < widths.length, path);
    assert.equal(args.length, 1, path);
    const pairs = Reflect.apply(fn, self, args);
    assert.deepEqual(Array.from(pairs, pair => pair[0]), keys, path);
    if (!entries) originalTable = args[0];
    assert.equal(args[0], originalTable, path);
    for (const [k, v] of pairs) {
      assert.equal(typeof v, "function", path);
      if (entries) assert.equal(v, functions.get(k), path);
      else functions.set(k, v);
      hitCounts.set(k, 0);
    }
    assert.equal(new Set(functions.values()).size, keys.length, path);
    entries++;
    completed = 0;
    shared = undefined;
    return pairs;
  });

  intercept(ctx.assert, "sameValue", (fn, self, args) => {
    ordinary++;
    return Reflect.apply(fn, self, args);
  });
  intercept(ctx.assert, "throws", (fn, self, args) => {
    assert.equal(args[0], ctx.TypeError, path);
    thrown++;
    return Reflect.apply(fn, self, args);
  });
  intercept(ctx, "RegExp", (fn, self, args) => {
    assert.equal(args[1], "g", path);
    local++;
    return Reflect.apply(fn, self, args);
  });
  intercept(proto, "substring", (fn, self, args) => {
    substring++;
    return Reflect.apply(fn, self, args);
  });
  intercept(proto, "replaceAll", (fn, self, args) => {
    replaceAll++;
    const [q, replacement] = args;
    if (!entries) {
      if (typeof replacement === "function") arrows++;
      try { return Reflect.apply(fn, self, args); }
      catch (error) {
        assert.equal(error.constructor, ctx.TypeError, path);
        caught++;
        throw error;
      }
    }
    const key = keys[Math.floor(completed / widths[entries-1])];
    if (typeof replacement === "string") {
      assert.equal(current, undefined, path);
      assert.equal(replacement, key, path);
      const value = Reflect.apply(fn, self, args);
      current = { key, q, self, value, arrow: false };
      return value;
    }
    assert.ok(current && !current.arrow, path);
    assert.equal(current.self, self, path);
    assert.equal(current.q, q, path);
    assert.equal(replacement, functions.get(key), path);
    current.arrow = true;
    let from = 0;
    const proxy = new Proxy(replacement, { apply(callback, receiver, actual) {
      const position = q.length === 0 ? from : self.indexOf(q, from);
      assert.equal(receiver, undefined, path);
      assert.deepEqual(Array.from(actual), [q, position, self], path);
      from = position + Math.max(1, q.length);
      strict++;
      hitCounts.set(key, hitCounts.get(key) + 1);
      return Reflect.apply(callback, receiver, actual);
    }});
    const value = Reflect.apply(fn, self, [q, proxy]);
    assert.equal(value, current.value, path);
    return value;
  });
  intercept(proto, "replace", (fn, self, args) => {
    replace++;
    if (!entries) return Reflect.apply(fn, self, args);
    assert.ok(current?.arrow, path);
    const [re, key] = args;
    assert.equal(current.self, self, path);
    assert.equal(current.key, key, path);
    assert.equal(Object.getPrototypeOf(re), ctx.RegExp.prototype, path);
    assert.equal(re.global, true, path);
    if (entries <= 2 || !shared) {
      assert.ok(!freshReceivers.has(re), path);
      freshReceivers.add(re);
      shared = re;
    } else assert.equal(re, shared, path);
    assert.equal(re.lastIndex, 0, path);
    const value = Reflect.apply(fn, self, args);
    assert.equal(re.lastIndex, 0, path);
    assert.equal(value, current.value, path);
    current = undefined;
    completed++;
    cells++;
    return value;
  });
  return {
    guest(global) {
      intercept(global, "RegExp", (fn, self, args) => {
        guestCalls.push(Array.from(args));
        const result = Reflect.apply(fn, self, args);
        assert.equal(Object.getPrototypeOf(result), fn.prototype, path);
        return result;
      });
    },
    check() {
      groupDone();
      assert.deepEqual(guestCalls, [[""], ["a", "g"]], path);
      assert.deepEqual({ entries, ordinary, thrown, caught, local, replace, replaceAll, substring,
        strict, arrows, cells, regexps: freshReceivers.size },
      { entries: 5, ordinary: 1559, thrown: 7, caught: 7, local: 112, replace: 476,
        replaceAll: 955, substring: 270, strict: 495, arrows: 2, cells: 473, regexps: 113 }, path);
    },
  };
}

function trial({ path, harness: helpers }, source, harness, mode, instrument) {
  const ctx = fresh();
  const run = (text, filename) =>
    new Script(text, { filename }).runInContext(ctx, { timeout: 3000 });
  for (const name of helpers) {
    const helper = harness.get(name);
    assert.equal(typeof helper, "string", path);
    run(helper, name);
  }
  const monitor = instrument ? trace(ctx, path) : undefined;
  let global;
  const host = Object.freeze({
    createRealm() {
      assert.equal(global, undefined, path);
      global = new Script("globalThis").runInContext(fresh(), { timeout: 1000 });
      assert.notEqual(global.RegExp.prototype, ctx.RegExp.prototype, path);
      assert.notEqual(global.TypeError, ctx.TypeError, path);
      assert.equal(global.$262, undefined, path);
      assert.equal(global.assert, undefined, path);
      monitor?.guest(global);
      return Object.freeze({ global });
    },
  });
  Object.defineProperty(ctx, "$262", { value: host });
  run((mode === "strict" ? '"use strict";\n' : "") + source, path);
  assert.ok(global, path);
  monitor?.check();
}

export function observeStringReplaceMatrix(row, source, harness) {
  validateStringReplaceMatrix(row);
  assert.equal(sha256(source), digest, row.path);
  for (const mode of row.modes) {
    trial(row, source, harness, mode, false);
    trial(row, source, harness, mode, true);
  }
  return row.modes.length;
}
