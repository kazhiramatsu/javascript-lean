// Host-dependent diagnostic for the spelling used in the pinned Script.
// A passing TypeError says nothing about the Segmenter constructor.
import assert from "node:assert/strict";
import { Script } from "node:vm";

function evalIn(ctx, src) {
  return new Script(src).runInContext(ctx, { timeout: 1000 });
}

export function traceIntlMissing(ctx, script, path) {
  assert.equal(path, "test/intl402/Segmenter/constructor/constructor/options-getoptionsobject.js");
  const { home, check, glob, intrinsic } =
    evalIn(ctx, "({home:Intl,check:assert,glob:globalThis,intrinsic:TypeError})");
  assert.equal(Reflect.has(home, "Segment"), false, path);
  assert.equal(typeof home.Segmenter, "function", path);
  const intl = Object.getOwnPropertyDescriptor(glob, "Intl");
  const throws = Object.getOwnPropertyDescriptor(check, "throws");
  assert.equal(intl.value, home, path);
  assert.equal(typeof throws.value, "function", path);
  const log = [];
  const wrapper = new Proxy(home, {
    get(obj, key) {
      const value = Reflect.get(obj, key, obj);
      log.push({ kind: "read", key, value });
      return value;
    },
  });
  const watched = new Proxy(throws.value, {
    apply(fn, self, argv) {
      const [expected, body] = argv;
      log.push({ kind: "assert", expected });
      const thunk = new Proxy(body, {
        apply(f, receiver, args) {
          try { return Reflect.apply(f, receiver, args); }
          catch (error) { log.push({ kind: "throw", error }); throw error; }
        },
      });
      return Reflect.apply(fn, self, [expected, thunk, ...argv.slice(2)]);
    },
  });
  Object.defineProperty(glob, "Intl", { ...intl, value: wrapper });
  try {
    Object.defineProperty(check, "throws", { ...throws, value: watched });
    script.runInContext(ctx, { timeout: 1000 });
    const rows = Array.from(evalIn(ctx, "optionsArguments"));
    assert.equal(rows.length, 7, path);
    assert.equal(log.length, 3 * rows.length, path);
    const seen = new Set();
    for (const i of rows.keys()) {
      const [a, b, c] = log.slice(3 * i, 3 * i + 3);
      assert.equal(a.kind, "assert", path);
      assert.equal(a.expected, intrinsic, path);
      assert.equal(b.kind, "read", path);
      assert.equal(b.key, "Segment", path);
      assert.equal(b.value, undefined, path);
      assert.equal(c.kind, "throw", path);
      assert.equal(c.error.constructor, intrinsic, path);
      assert.equal(Object.getPrototypeOf(c.error), intrinsic.prototype, path);
      seen.add(c.error);
    }
    assert.equal(seen.size, rows.length, path);
    assert.equal(Reflect.has(home, "Segment"), false, path);
  } finally {
    Object.defineProperty(check, "throws", throws);
    Object.defineProperty(glob, "Intl", intl);
  }
}

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const path = "test/intl402/Segmenter/constructor/constructor/options-getoptionsobject.js";
const digest = "e78942de25bbb4278f64c58d0e25a03b51b032216836976b6dccb54f54d7004e";
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

export function validateIntlMissing(row,profile) {
  assert.equal(profile,"intlMissing");
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Intl.Segmenter","BigInt"],[],[...helpers.keys()]],path);
}

function realm(harness) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const name of helpers.keys()) {
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

export function observeIntlMissing({row,source,profile},harness) {
  validateIntlMissing(row,profile);
  assert.equal(sha256(source),digest,path);
  for (const [name,hash] of helpers) assert.equal(sha256(harness.get(name)),hash,name);
  for (const mode of row.modes) {
    const script = new Script((mode === "strict" ? '"use strict";\n' : "")+source,{filename:path});
    script.runInContext(realm(harness),{timeout:1000});
    traceIntlMissing(realm(harness),script,path);
  }
  return row.modes.length;
}
