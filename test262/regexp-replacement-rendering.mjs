// A native execution and one alternate source-getter replay per mode.
// Count only the original-mode executions as diagnostics.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

export const regExpReplacementRenderingProfile = "regExpReplacementRendering";
const files = new Map([
  ["test/built-ins/String/prototype/replace/replaceValue-evaluation-order-regexp-object.js",
    "6b7c89c9e02851624c9bed27279235e1701c3d1f84e970abf0c75b50b70415d6"],
  ["test/built-ins/String/prototype/replaceAll/searchValue-tostring-regexp.js",
    "013c0f9cbf456ab9ba07fc679777dbcb1cfc9e65195d0d5bcaf1ca7d863e67e2"]
]);

export function validateRegExpReplacementRendering(row, profile) {
  const {path} = row;
  assert.equal(profile, regExpReplacementRenderingProfile, path);
  assert.ok(files.has(path), path);
  assert.equal(row.sha256, files.get(path), path);
  const features = path.includes("/replaceAll/") ? ["String.prototype.replaceAll","Symbol.replace"] : [];
  assert.deepEqual([row.phase, row.type, row.flags, row.modes, row.features, row.includes, row.harness],
    ["positive", null, [], ["sloppy","strict"], features, [], [...scripts.keys()]], path);
}

// Compare both renderers on the same source bytes, with a fresh realm for each.
// The native path leaves source untouched. In a separate run the getter
// returns a non-capturing group around the original pattern.
function run(row, mode, source, harness, alternate) {
  const {path} = row;
  const label = path + " [" + mode + ", " + (alternate ? "grouped" : "native") + "]";
  const ctx = scriptContext({codeGeneration:{strings:false, wasm:false}});
  for (const name of row.harness) {
    const code = harness.get(name);
    assert.equal(typeof code, "string", label);
    assert.equal(sha256(code), scripts.get(name), label);
    new Script(code, {filename:name}).runInContext(ctx, {timeout:1000});
  }
  const search = path.includes("/replaceAll/");
  const raw = search ? "." : "$";
  const flags = search ? ["g","gy","gi","giy"] : ["",""];
  const triple = flag => ["aa z z aa", "aa z z aa", "/./" + flag];
  const final = "aa z /./iyg /./gyi z aa";
  const expected = search ?
    (alternate ? [["aa /./g /./g aa","aa z z aa","/./g"]] :
      [triple("g"),triple("gy"),triple("gi"),[final,final,"/./iyg"]]) :
    [["",""], [1,1], [alternate ? "/(?:$)/" : "/$/", "/$/"]];
  const rx = ctx.RegExp.prototype;
  const descriptor = Object.getOwnPropertyDescriptor(rx, "source");
  const flagGetter = Object.getOwnPropertyDescriptor(rx, "flags").get;
  const base = ctx.Test262Error.prototype;
  const assertions = ctx.assert;
  const visits = [], rows = [];
  let calls = 0, completed = 0, failure;
  const checkObject = (o, index) => {
    assert.equal(Object.getPrototypeOf(o), rx, label);
    expectData(label, o, "lastIndex", 0, true, false, false);
    assert.equal(Reflect.apply(descriptor.get, o, []), raw, label);
    assert.equal(Reflect.apply(flagGetter, o, []), flags[index], label);
    if (search) expectData(label, o, ctx.Symbol.replace, undefined, false, false, false);
    else assert.equal(Object.hasOwn(o, "toString"), index === 0, label);
  };
  const instrumented = new Proxy(descriptor.get, {
    apply(fn, receiver, args) {
      assert.equal(args.length, 0, label);
      assert.equal(completed, 2 * visits.length, label);
      assert.ok(visits.length < (search ? 1 : 2), label);
      assert.ok(!visits.includes(receiver), label);
      checkObject(receiver, visits.length);
      visits.push(receiver);
      const body = Reflect.apply(fn, receiver, args);
      return "(?:" + body + ")";
    }
  });
  if (alternate) Object.defineProperty(rx, "source", {...descriptor, get:instrumented});
  assertions.sameValue = new Proxy(assertions.sameValue, {
    apply(fn, receiver, args) {
      assert.equal(receiver, assertions, label);
      const n = calls++;
      assert.ok(n < expected.length, label);
      assert.equal(args.length, expected[n].length, label);
      args.forEach((v,i) => assert.equal(v, expected[n][i], label));
      if (search) {
        const re = ctx.searchValue;
        assert.ok(!rows.includes(re), label);
        if (alternate) assert.equal(re, visits[0], label);
        checkObject(re, n);
        expectData(label, ctx, "searchValue", re, true, true, false);
        expectData(label, ctx, "result", args[0], true, true, false);
        rows.push(re);
      }
      try {
        const value = Reflect.apply(fn, receiver, args);
        assert.equal(value, undefined, label);
        completed++;
        return value;
      } catch (error) {
        assert.equal(alternate, true, label);
        assert.equal(n, expected.length - 1, label);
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
  } else assert.equal(result, undefined, label);
  assert.equal(calls, expected.length, label);
  assert.equal(completed, expected.length - Number(alternate), label);
  assert.equal(Object.getOwnPropertyDescriptor(rx, "source").get, alternate ? instrumented : descriptor.get, label);
  assert.equal(visits.length, alternate ? (search ? 1 : 2) : 0, label);
  if (!search) {
    // Read lexical bindings in the same realm without invoking the override.
    const state = new Script("({calls,replaceValue,newString,oldToString})")
      .runInContext(ctx, {timeout:1000});
    assert.equal(state.calls, 1, label);
    assert.equal(state.newString, "", label);
    const re = state.replaceValue;
    if (alternate) assert.equal(re, visits[0], label);
    checkObject(re, 0);
    expectData(label, re, "toString", re.toString, true, true, true);
    assert.equal(typeof re.toString, "function", label);
    const bound = state.oldToString;
    assert.equal(typeof bound, "function", label);
    expectData(label, bound, "name", "bound toString", false, false, true);
    expectData(label, bound, "length", 0, false, false, true);
  }
}

export function observeRegExpReplacementRendering(selection, harness) {
  const seen = new Set();
  let count = 0;
  for (const {row, profile, source} of selection) {
    validateRegExpReplacementRendering(row, profile);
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
