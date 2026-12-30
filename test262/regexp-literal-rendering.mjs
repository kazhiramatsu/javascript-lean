// Native, observed and alternate source-getter replays per mode.
// Count only the original-mode executions as diagnostics.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

export const regExpLiteralRenderingProfile = "regExpLiteralRendering";
const files = new Map([
  ["test/annexB/built-ins/RegExp/RegExp-leading-escape.js",
    "05bf959e58f981b5ba882ebfb43c031be73ea61c6a13a5f281527ffcdc6cc636"],
  ["test/annexB/built-ins/RegExp/RegExp-trailing-escape.js",
    "36f65342fa9c5872a75b61cc1f276f205fd7f7c7917ffb0ae192b4da2c5b5f12"],
  ["test/language/literals/regexp/S7.8.5_A1.1_T1.js",
    "143373d24d3d76e48d5fc20c4d87a0777dc972989825c77d9ee2dfb8e07a8ac3"],
  ["test/language/literals/regexp/S7.8.5_A1.4_T1.js",
    "e5a02a0c91faea716ae5842f48530b7402a91344d95d7e35002e5d5d506b7799"],
  ["test/language/literals/regexp/S7.8.5_A2.1_T1.js",
    "3a9d95407e7fa7281fb7f9f0325fe5c15132f1960e99c33f5e9420c24faba376"],
  ["test/language/literals/regexp/S7.8.5_A2.4_T1.js",
    "247f5f585de46c6d59a1bb83bb51e30e7f3e2817e7e50fbc18dc743c2a2c51db"],
  ["test/language/literals/regexp/mongolian-vowel-separator-eval.js",
    "203ffcfe642a721b6a2299d9f0be40413f086a54746dae97bf39c83c425459f0"],
  ["test/language/literals/regexp/mongolian-vowel-separator.js",
    "609f92de6627ab9b791c1f8dfc8bad547df3dd35df65729e478bfd287c1692bd"]
]);

export function validateRegExpLiteralRendering(row, profile) {
  const {path} = row;
  assert.equal(profile, regExpLiteralRenderingProfile, path);
  assert.ok(files.has(path), path);
  assert.equal(row.sha256, files.get(path), path);
  const features = path.includes("/mongolian-vowel-") ? ["u180e"] : [];
  assert.deepEqual([row.phase, row.type, row.flags, row.modes, row.features, row.includes, row.harness],
    ["positive", null, [], ["sloppy","strict"], features, [], [...scripts.keys()]], path);
}

// Compact spelling, decoded UTF-16 text for the initial comparison.
// Only that comparison runs to the failure under the escaped policy.
const patterns = new Map([
  ["RegExp-leading-escape.js", ["\\1","\\a"]],
  ["RegExp-trailing-escape.js", ["a\\1","a\\a"]],
  ["S7.8.5_A1.1_T1.js", ["1","a",";"," ","\\u0041"]],
  ["S7.8.5_A1.4_T1.js", ["\\;","\\ "]],
  ["S7.8.5_A2.1_T1.js", ["1a","aa",",;","  ","a\\u0041"]],
  ["S7.8.5_A2.4_T1.js", [",\\;"," \\ "]],
  ["mongolian-vowel-separator-eval.js", ["\u180e"]],
  ["mongolian-vowel-separator.js", ["\u180e"]]
]);

function alternate(first) {
  // None of the initial comparisons contain a Unicode escape. A
  // terminal decimal digit in these capture-free cases is octal.
  const decoded = first.replace(/\\([1-7])$/, (_, d) => String.fromCharCode(+d))
    .replace(/\\([aeghijlmoqyz])$/, "$1").replace(/\\([; ])/g, "$1");
  assert.ok(!decoded.includes("\\"));
  let out = "";
  for (let i = 0; i < decoded.length; ++i)
    out += "\\u" + decoded.charCodeAt(i).toString(16).padStart(4, "0");
  assert.notEqual(out, first);
  return out;
}

function run(row, mode, source, harness, policy) {
  const {path} = row;
  const label = path + " [" + mode + ", " + policy + "]";
  const names = patterns.get(path.split("/").pop());
  assert.ok(names?.length, label);
  const nested = path.endsWith("-eval.js");
  const sameValue = path.includes("/mongolian-vowel-") || path.startsWith("test/annexB/");
  const escaped = policy === "escaped";
  const ctx = scriptContext({codeGeneration:{strings:nested, wasm:false}});
  for (const name of row.harness) {
    const code = harness.get(name);
    assert.equal(typeof code, "string", label);
    assert.equal(sha256(code), scripts.get(name), label);
    new Script(code, {filename:name}).runInContext(ctx, {timeout:1000});
  }
  const rx = ctx.RegExp.prototype;
  const descriptor = Object.getOwnPropertyDescriptor(rx, "source");
  const flagGetter = Object.getOwnPropertyDescriptor(rx, "flags").get;
  const base = ctx.Test262Error.prototype;
  const first = names[0], other = alternate(first);
  const seen = new Set();
  let called = 0, failure;
  if (policy !== "native") {
    Object.defineProperty(rx, "source", {...descriptor, get:new Proxy(descriptor.get, {
      apply(fn, receiver, args) {
        assert.equal(args.length, 0, label);
        assert.equal(Object.getPrototypeOf(receiver), rx, label);
        expectData(label, receiver, "lastIndex", 0, true, false, false);
        assert.equal(Object.hasOwn(receiver, "source"), false, label);
        assert.equal(seen.has(receiver), false, label);
        assert.equal(Reflect.apply(flagGetter, receiver, []), "", label);
        const raw = Reflect.apply(fn, receiver, args);
        assert.equal(raw, names[seen.size], label);
        seen.add(receiver);
        return escaped ? other : raw;
      }
    })});
    const assertions = ctx.assert;
    assertions.sameValue = new Proxy(assertions.sameValue, {
      apply(fn, receiver, args) {
        assert.equal(sameValue, true, label);
        assert.equal(receiver, assertions, label);
        const expected = names[called++];
        assert.equal(seen.size, called, label);
        assert.equal(args.length, 2, label);
        assert.equal(args[0], escaped ? other : expected, label);
        assert.equal(args[1], expected, label);
        try {
          const result = Reflect.apply(fn, receiver, args);
          assert.equal(result, undefined, label);
          return result;
        } catch (error) {
          failure = error;
          throw error;
        }
      }
    });
  }
  const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source, {filename:path});
  let abrupt = false, caught, result;
  try { result = script.runInContext(ctx, {timeout:1000}); }
  catch (error) { abrupt = true; caught = error; }
  assert.equal(abrupt, escaped, label);
  if (policy === "native") {
    assert.equal(result, undefined, label);
    assert.equal(Object.getOwnPropertyDescriptor(rx, "source").get, descriptor.get, label);
    return;
  }
  assert.equal(called, sameValue ? (escaped ? 1 : names.length) : 0, label);
  assert.equal(seen.size, escaped ? 1 : names.length, label);
  if (escaped) {
    assert.equal(Object.getPrototypeOf(caught), base, label);
    if (sameValue) assert.equal(caught, failure, label);
    else assert.equal(caught.message, "#1: /" + first + "/", label);
  } else assert.equal(result, undefined, label);
}

export function observeRegExpLiteralRendering(selection, harness) {
  const seen = new Set();
  let count = 0;
  for (const {row, profile, source} of selection) {
    validateRegExpLiteralRendering(row, profile);
    assert.equal(seen.has(row.path), false, row.path);
    seen.add(row.path);
    assert.equal(sha256(source), files.get(row.path), row.path);
    for (const mode of row.modes) {
      run(row, mode, source, harness, "native");
      run(row, mode, source, harness, "observed");
      run(row, mode, source, harness, "escaped");
      count++;
    }
  }
  return count;
}
