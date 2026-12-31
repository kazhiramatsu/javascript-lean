// Diagnostic only. Count each original Script mode once.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { scriptContext } from "./realm.mjs";
import { expectData } from "./annex-eval-common.mjs";

export const regExpFactoryRenderingProfile = "regExpFactoryRendering";
const files = new Map([
  ["test/built-ins/RegExp/S15.10.3.1_A3_T1.js",
    "727e4690240840849b51397c21c9e6e4b4b0e4d7b6e3458263ce81cdb190d1bf"],
  ["test/built-ins/RegExp/S15.10.3.1_A3_T2.js",
    "2760fff7bf3410df323bb0d6a4892f430303d0f17eb2f16c42e1ddb2aa93d370"],
  ["test/built-ins/RegExp/S15.10.4.1_A4_T1.js",
    "9008de443d6454e89e6ba3c35b3d4c7db8a9d94dcc8373ead3fd64db8fb966b8"],
  ["test/built-ins/RegExp/S15.10.4.1_A4_T4.js",
    "8bc34ad2daaed4bd1e0fa66de83d809fe583b91054e0014cdec4a331fd53f5ac"]
]);

export function validateRegExpFactoryRendering(row, profile) {
  const {path} = row;
  assert.equal(profile, regExpFactoryRenderingProfile, path);
  assert(files.has(path), path);
  assert.equal(files.get(path), row.sha256, path);
  assert.deepEqual([row.phase, row.type, row.flags, row.modes, row.features, row.includes, row.harness],
    ["positive", null, [], ["sloppy", "strict"], [], [], [...scripts.keys()]], path);
}

function observe({row, source}, harness, mode, policy) {
  const {path} = row;
  const label = path + " [" + mode + ", " + policy + "]";
  const ctx = scriptContext({codeGeneration: {strings: false, wasm: false}});
  for (const name of row.harness) {
    const input = harness.get(name);
    assert.equal(sha256(input), scripts.get(name), label);
    new Script(input, {filename: name}).runInContext(ctx, {timeout: 1000});
  }
  const saved = path.endsWith("3.1_A3_T1.js");
  const converter = path.endsWith("3.1_A3_T2.js");
  const flags = saved ? "i" : converter ? "gm" : "";
  const body = saved ? "d+" : converter ? "[a-c]*" : "null";
  const name = flags ? "__instance" : "__re";
  const native = policy === "native", alternate = policy === "grouped";
  const ctor = ctx.RegExp;
  const rx = ctor.prototype;
  const reported = alternate ? "(?:" + body + ")" : body;
  const trace = [];
  const receivers = [];
  const get = key => Object.getOwnPropertyDescriptor(rx, key);
  const sourceGetter = get("source").get;
  let rejected;
  if (!native) {
    for (const key of ["source","multiline","global","ignoreCase"]) {
      const d = get(key);
      Object.defineProperty(rx, key, {...d, get: new Proxy(d.get, {
        apply(fn, self, args) {
          trace.push(key);
          receivers.push(self);
          assert.equal(args.length, 0, label);
          const value = Reflect.apply(fn, self, args);
          if (key !== "source") return value;
          assert.equal(value, body, label);
          return reported;
        }
      })});
    }
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
      apply(fn, self, args) {
        assert.equal(self, ctx.assert, label);
        assert.equal(args.length, 3, label);
        assert.equal(typeof args[2], "string", label);
        trace.push([args[0],args[1]]);
        try { return Reflect.apply(fn, self, args); }
        catch (e) { rejected = e; throw e; }
      }
    });
  }
  const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source, {filename: path});
  let error, value, failed = false;
  try {
    value = script.runInContext(ctx, {timeout: 1100});
  } catch (e) {
    failed = true;
    error = e;
  }
  assert.equal(failed, alternate, label);
  if (alternate) {
    assert.equal(error, rejected, label);
    assert.equal(Object.getPrototypeOf(error), ctx.Test262Error.prototype, label);
  } else assert.equal(value, undefined, label);
  assert.equal(ctx.RegExp, ctor, label);
  const obj = ctx[name];
  if (saved) assert.equal(ctx.__re, body, label);
  assert.equal(Object.getPrototypeOf(obj), rx, label);
  assert.equal(obj.constructor, ctor, label);
  for (const key of ["source","multiline","ignoreCase","global","constructor"]) {
    assert.equal(Object.hasOwn(obj, key), false, label);
  }
  expectData(label, obj, "lastIndex", 0, true, false, false);
  assert.equal(Reflect.apply(sourceGetter, obj, []), body, label);
  const expected = flags ? [[ctor,ctor]] : [];
  expected.push("source", [reported,body]);
  if (!flags && !alternate) {
    expected.push("multiline",[false,false],"global",[false,false],"ignoreCase",[false,false]);
  }
  assert.deepEqual(trace, native ? [] : expected, label);
  for (const receiver of receivers) assert.equal(receiver, obj, label);
  // Check the actual flags only after checking the complete Script trace.
  assert.equal(obj.flags, flags, label);
}

export function observeRegExpFactoryRendering(selection, harness) {
  let count = 0;
  const seen = new Set();
  for (const item of selection) {
    const {row, profile, source} = item;
    validateRegExpFactoryRendering(row, profile);
    assert(!seen.has(row.path), row.path);
    seen.add(row.path);
    assert.equal(sha256(source), files.get(row.path), row.path);
    for (const mode of row.modes) {
      for (const policy of ["native", "compact", "grouped"]) observe(item, harness, mode, policy);
      count++;
    }
  }
  return count;
}
