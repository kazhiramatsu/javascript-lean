// Diagnostic only. Count each original Script mode once.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { scriptContext } from "./realm.mjs";
import { expectData } from "./annex-eval-common.mjs";

export const regExpCaseRenderingProfile = "regExpCaseRendering";
const files = new Map([
  ["test/built-ins/String/prototype/toLocaleLowerCase/S15.5.4.17_A1_T14.js",
    "07665f4fab59291cc856d95cd2b98e60221a4c7c21421809dc6f95590273862a"],
  ["test/built-ins/String/prototype/toLocaleUpperCase/S15.5.4.19_A1_T14.js",
    "51b34057fa00a48fc88e35e4cf9c4ace3e1ea2b0c5dd3bcf33f08e98f682815d"],
  ["test/built-ins/String/prototype/toLowerCase/S15.5.4.16_A1_T14.js",
    "2d9342d1661c047b39dc5e125c1a7ebfe89e006c0877fdc3aca487be12f375e4"],
  ["test/built-ins/String/prototype/toUpperCase/S15.5.4.18_A1_T14.js",
    "e6032dbd64e644e386c8c583a8274d545f395470b0b419f0067b0e1219e1be50"]
]);

export function validateRegExpCaseRendering(row, profile) {
  const {path} = row;
  assert.equal(profile, regExpCaseRenderingProfile, path);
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
  const method = path.split("/").at(-2);
  const lower = method.endsWith("LowerCase");
  const before = lower ? "ABC" : "abc";
  const after = lower ? "abc" : "ABC";
  const plain = "/" + after + "/";
  const changed = "/(?:" + after + ")/";
  const rx = ctx.RegExp.prototype;
  const st = ctx.String.prototype;
  const alternate = policy === "grouped";
  const native = policy === "native";
  if (method.startsWith("toLocale")) {
    assert.equal(new ctx.Intl.DateTimeFormat().resolvedOptions().locale, "en-US", label);
    assert.equal(Reflect.apply(st[method], "/" + before + "/", []), plain, label);
    assert.equal(Reflect.apply(st[method], "/(?:" + before + ")/", []), changed, label);
  }
  const trace = [];
  const receivers = [];
  const descriptor = Object.getOwnPropertyDescriptor(rx, "source");
  if (!native) {
    const wrap = (target, kind, expected, observed) => new Proxy(target, {
      apply(fn, self, args) {
        trace.push(kind);
        receivers.push(self);
        assert.equal(args.length, 0, label);
        const result = Reflect.apply(fn, self, args);
        assert.equal(result, expected, label);
        return observed ?? result;
      }
    });
    const flags = Object.getOwnPropertyDescriptor(rx, "flags");
    Object.defineProperty(rx, "source", {...descriptor, get: wrap(descriptor.get, "source",
      before, alternate ? "(?:" + before + ")" : before)});
    Object.defineProperty(rx, "flags", {...flags, get: wrap(flags.get, "flags", "")});
    rx.toString = wrap(rx.toString, "print", alternate ? "/(?:" + before + ")/" : "/" + before + "/");
    st[method] = wrap(st[method], "call", alternate ? changed : plain);
  }
  const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source, {filename: path});
  let thrown = false, error;
  try {
    const value = script.runInContext(ctx, {timeout: 1100});
    assert.equal(value, undefined, label);
  } catch (e) {
    error = e;
    thrown = true;
  }
  assert.equal(thrown, alternate, label);
  if (alternate) {
    assert.equal(Object.getPrototypeOf(error), ctx.Test262Error.prototype, label);
    const message = '#1: var __reg = new RegExp("' + before + '"); __reg.' + method +
      ' = String.prototype.' + method + '; __reg.' + method + '() === "' + plain + '". Actual: ';
    assert.equal(error.message, message + changed, label);
  }
  const obj = ctx.__reg;
  assert.equal(Object.getPrototypeOf(obj), rx, label);
  expectData(label, obj, method, st[method], true, true, true);
  expectData(label, obj, "lastIndex", 0, true, false, false);
  assert.equal(Object.hasOwn(obj, "source"), false, label);
  assert.equal(Reflect.apply(descriptor.get, obj, []), before, label);
  const one = ["call", "print", "source", "flags"];
  assert.deepEqual(trace, native ? [] : alternate ? [...one, ...one] : one, label);
  for (const value of receivers) assert.equal(value, obj, label);
}

export function observeRegExpCaseRendering(selection, harness) {
  let count = 0;
  const seen = new Set();
  for (const item of selection) {
    const {row, profile, source} = item;
    validateRegExpCaseRendering(row, profile);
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
