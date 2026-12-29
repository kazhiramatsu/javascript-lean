import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { constants, createContext, Script } from "node:vm";
import { validateHTMLDDA } from "./html-dda-plan.mjs";

assert.deepEqual(process.execArgv, ["--disallow-code-generation-from-strings"]);
assert.equal(process.env.NODE_OPTIONS, "");
const packet = JSON.parse(readFileSync(0, "utf8"));
const expected = validateHTMLDDA(packet);
const { create } = createRequire(import.meta.url)(`../target/test262-html-dda/${process.version}/host.node`);

function fresh() {
  assert.ok(constants.DONT_CONTEXTIFY);
  const ctx = createContext(constants.DONT_CONTEXTIFY, {
    codeGeneration: { strings: false, wasm: false }, microtaskMode: "afterEvaluate",
  });
  const run = (source, filename = "host-probe") =>
    new Script(source, { filename }).runInContext(ctx, { timeout: 1000 });
  const [value, trace, callable, constructible] = create(run("({})"));
  assert.equal(callable, true);
  assert.equal(constructible, false);
  run(`value => {
    const host = Object.create(null);
    Object.defineProperty(host, "IsHTMLDDA", { value, enumerable: true });
    Object.defineProperty(globalThis, "$262", { value: Object.freeze(host) });
  }`)(value);
  const check = () => {
    assert.equal(ctx.$262.IsHTMLDDA, value);
    assert.equal(trace[3], 0, "unsupported IsHTMLDDA invocation");
    assert.equal(trace[4], 0, "unsupported IsHTMLDDA construction");
  };
  // Program-visible data stays untouched. These calls use only the native
  // callback, with a private child counter inaccessible from the Script.
  assert.equal(run(`(() => {
    const x = $262.IsHTMLDDA;
    return Object.getPrototypeOf(x) === Object.prototype &&
      Object(x) === x && typeof x === "undefined" && !x && !Boolean(x) &&
      x == null && null == x && undefined == x && x == undefined &&
      x !== undefined && x !== null && x === x && (x ?? 7) === x &&
      x() === null && x(undefined) === null && x("") === null &&
      Reflect.apply(x, {}, ["", 4]) === null;
  })()`), true);
  check();
  assert.deepEqual(trace, [1, 1, 2, 0, 0]);
  const base = trace.slice(0, 3);
  const calls = () => {
    check();
    return base.map((n, i) => trace[i] - n);
  };
  return { run, calls, constructible };
}

function probe() {
  assert.throws(() => create({}), TypeError);
  const { run, calls, constructible } = fresh();
  assert.equal(run(`(() => {
    if (typeof require !== "undefined" || typeof process !== "undefined") return false;
    try { Function("return 1")(); return false; } catch (e) { return e instanceof EvalError; }
  })()`), true);
  assert.equal(run(`(() => {
    const x = $262.IsHTMLDDA;
    x.marker = 7;
    try {
      return x.marker === 7 && delete x.marker &&
        Reflect.apply(x, null, []) === null && x(undefined, 7) === null && x("", 7) === null;
    } finally { delete x.marker; }
  })()`), true);
  assert.deepEqual(calls(), [1, 1, 1]);
  assert.equal(run(`(() => {
    try { $262.IsHTMLDDA({ toString() { throw new Error("coerced"); } }); }
    catch (e) { return e instanceof TypeError; }
    return false;
  })()`), true);
  assert.throws(calls, /unsupported IsHTMLDDA invocation/);
  const other = fresh();
  assert.equal(other.run(`(() => {
    try { new $262.IsHTMLDDA(); } catch (e) { return e instanceof TypeError; }
    return false;
  })()`), true);
  assert.deepEqual(other.calls(), [0, 0, 0]);
  assert.equal(other.run(`(() => {
    const d = $262.IsHTMLDDA;
    let read = false;
    Object.defineProperty(d, "prototype", { get() { read = true; } });
    try { Reflect.construct(Object, [], d); } catch (e) { return !read && e instanceof TypeError; }
    return false;
  })()`), true);
  return { constructible, rejectedOther: true, rejectedNew: true, supported: [1, 1, 1] };
}

function execute() {
  const { run, calls, constructible } = fresh();
  for (const [name, source] of packet.files) run(source, "harness/" + name);
  assert.deepEqual(calls(), [0, 0, 0]);
  const { mode, row, source } = packet;
  run((mode === "strict" ? '"use strict";\n' : "") + source, row.path);
  const observed = calls();
  assert.deepEqual(observed, expected);
  return { mode, path: row.path, constructible, calls: observed };
}

const result = packet.action === "probe" ? probe() : execute();
process.stdout.write(JSON.stringify({ action: packet.action, verified: true, ...result }) + "\n");
