// A native execution and one alternate source-getter replay per mode.
// Count only the original-mode executions as diagnostics.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

export const regExpStatementRenderingProfile = "regExpStatementRendering";
const files = new Map([
  ["test/language/statementList/eval-block-regexp-literal-flags.js",
    "7ac7d3fe28a043de1197dd558dd0151471fe0ccd622d62e8b583499ef6880b57"],
  ["test/language/statementList/eval-block-regexp-literal.js",
    "aded25ecd4f0a2e82e8d5ff852d90e9a7320be83fa875b99adc89b8e306d1183"],
  ["test/language/statementList/eval-class-regexp-literal-flags.js",
    "41d7f524f22669576f7fe0e64d8b6c9693ebcb1b119c95adc9e8762a89dc10b5"],
  ["test/language/statementList/eval-class-regexp-literal.js",
    "d9ace48a17999979a783e4ee1584f7db536c49016576b5df319f753afec71830"],
  ["test/language/statementList/eval-fn-regexp-literal-flags.js",
    "7c8a3228ca7be15592b397da95bd377fb81d49eaeabf4ef0c88f981cd11a7b4d"],
  ["test/language/statementList/eval-fn-regexp-literal.js",
    "77a3d4296ae15d99f1a779e623e504fbb181dde57e37a4587e97eb4e5035fb91"]
]);

export function validateRegExpStatementRendering(row, profile) {
  const {path} = row;
  assert.equal(profile, regExpStatementRenderingProfile, path);
  assert.ok(files.has(path), path);
  assert.equal(row.sha256, files.get(path), path);
  const features = path.includes("/eval-class-") ? ["class"] : [];
  assert.deepEqual([row.phase, row.type, row.flags, row.modes, row.features, row.includes, row.harness],
    ["positive", null, ["generated"], ["sloppy","strict"], features, [], [...scripts.keys()]], path);
}

function checkBinding(ctx, path, mode, label) {
  // Both class declaration and strict eval function stay inside eval.
  assert.equal("C" in ctx, false, label);
  if (mode === "strict" || !path.includes("/eval-fn-")) {
    assert.equal("fn" in ctx, false, label);
    return;
  }
  const f = ctx.fn;
  expectData(label, ctx, "fn", f, true, true, true);
  assert.equal(typeof f, "function", label);
  assert.equal(Object.getPrototypeOf(f), ctx.Function.prototype, label);
  expectData(label, f, "name", "fn", false, false, true);
  expectData(label, f, "length", 0, false, false, true);
  expectData(label, f, "prototype", f.prototype, true, false, false);
  assert.equal(Object.getPrototypeOf(f.prototype), ctx.Object.prototype, label);
  expectData(label, f.prototype, "constructor", f, true, false, true);
}

function run(row, mode, source, harness, alternate) {
  const {path} = row;
  const label = path + " [" + mode + ", " + (alternate ? "hex" : "native") + "]";
  const ctx = scriptContext({codeGeneration:{strings:true, wasm:false}});
  for (const name of row.harness) {
    const code = harness.get(name);
    assert.equal(typeof code, "string", label);
    assert.equal(sha256(code), scripts.get(name), label);
    new Script(code, {filename:name}).runInContext(ctx, {timeout:1000});
  }
  for (const name of ["result","C","fn"]) assert.equal(name in ctx, false, label);
  const rx = ctx.RegExp.prototype;
  const descriptor = Object.getOwnPropertyDescriptor(rx, "source");
  const flagGetter = Object.getOwnPropertyDescriptor(rx, "flags").get;
  const base = ctx.Test262Error.prototype;
  const global = path.endsWith("-flags.js");
  const flags = global ? "g" : "";
  const expected = [rx, flags, "/1/" + flags];
  const variant = "\\x31";
  const actual = [rx, flags, "/" + (alternate ? variant : "1") + "/" + flags];
  const assertions = ctx.assert;
  let visited = 0, calls = 0, completed = 0, failure;
  if (alternate) {
    Object.defineProperty(rx, "source", {...descriptor, get:new Proxy(descriptor.get, {
      apply(fn, receiver, args) {
        assert.equal(args.length, 0, label);
        assert.equal(receiver, ctx.result, label);
        assert.equal(completed, 2, label);
        assert.equal(visited++, 0, label);
        assert.equal(Reflect.apply(fn, receiver, args), "1", label);
        return variant;
      }
    })});
  }
  assertions.sameValue = new Proxy(assertions.sameValue, {
    apply(fn, receiver, args) {
      assert.equal(receiver, assertions, label);
      assert.equal(args.length, 2, label);
      const n = calls++;
      assert.ok(n < 3, label);
      assert.equal(args[0], actual[n], label);
      assert.equal(args[1], expected[n], label);
      try {
        const value = Reflect.apply(fn, receiver, args);
        assert.equal(value, undefined, label);
        completed++;
        return value;
      } catch (error) {
        assert.equal(alternate, true, label);
        assert.equal(n, 2, label);
        assert.equal(Object.getPrototypeOf(error), base, label);
        failure = error;
        throw error;
      }
    }
  });
  const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source, {filename:path});
  let abrupt = false, caught, result;
  try { result = script.runInContext(ctx, {timeout:1000}); }
  catch (error) { abrupt = true; caught = error; }
  assert.equal(abrupt, alternate, label);
  if (alternate) {
    assert.ok(failure, label);
    assert.equal(caught, failure, label);
  } else {
    assert.equal(result, undefined, label);
    assert.equal(Object.getOwnPropertyDescriptor(rx, "source").get, descriptor.get, label);
  }
  assert.equal(calls, 3, label);
  assert.equal(completed, alternate ? 2 : 3, label);
  assert.equal(visited, alternate ? 1 : 0, label);
  const re = ctx.result;
  expectData(label, ctx, "result", re, true, true, false);
  assert.equal(Object.getPrototypeOf(re), rx, label);
  expectData(label, re, "lastIndex", 0, true, false, false);
  assert.equal(Reflect.apply(descriptor.get, re, []), "1", label);
  assert.equal(Reflect.apply(flagGetter, re, []), flags, label);
  checkBinding(ctx, path, mode, label);
}

export function observeRegExpStatementRendering(selection, harness) {
  const seen = new Set();
  let count = 0;
  for (const {row, profile, source} of selection) {
    validateRegExpStatementRendering(row, profile);
    assert.equal(seen.has(row.path), false, row.path);
    seen.add(row.path);
    assert.equal(sha256(source), files.get(row.path), row.path);
    for (const mode of row.modes) {
      run(row, mode, source, harness, false);
      run(row, mode, source, harness, true);
      count++;
    }
  }
  return count;
}
