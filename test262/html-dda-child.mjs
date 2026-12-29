import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { constants, createContext, Script } from "node:vm";
import { htmlDDAAsync, htmlDDATyped, htmlDDAReflect, needsDirectEval, validateHTMLDDA } from "./html-dda-plan.mjs";

assert.equal(process.env.NODE_OPTIONS, "");
const packet = JSON.parse(readFileSync(0, "utf8"));
const expected = validateHTMLDDA(packet);
const direct = needsDirectEval(packet);
assert.deepEqual(process.execArgv, direct ? [] : ["--disallow-code-generation-from-strings"]);
const { create } = createRequire(import.meta.url)(`../target/test262-html-dda/${process.version}/host.node`);

function fresh(strings = false) {
  assert.ok(constants.DONT_CONTEXTIFY);
  const ctx = createContext(constants.DONT_CONTEXTIFY, {
    codeGeneration: { strings, wasm: false }, microtaskMode: "afterEvaluate",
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

// Reconcile the helper's actual constructor and argument factory lists with
// the modeled calls. The optional ninth factory depends on the child realm.
function expectedTypedCalls(run) {
  assert.deepEqual(expected, [80, 0, 0]);
  const constructors = [
    "Float64Array", "Float32Array", "Float16Array", "Int32Array", "Int16Array",
    "Int8Array", "Uint32Array", "Uint16Array", "Uint8Array", "Uint8ClampedArray",
  ];
  const factories = [
    "makePassthrough", "makeArray", "makeArrayLike", "makeIterable", "makeArrayBuffer",
    "makeResizableArrayBuffer", "makeGrownArrayBuffer", "makeShrunkArrayBuffer",
  ];
  if (run("typeof ArrayBuffer.prototype.transferToImmutable === 'function'")) {
    factories.push("makeImmutableArrayBuffer");
  }
  const actual = JSON.parse(run(`JSON.stringify(
    [typedArrayConstructors, typedArrayCtorArgFactories].map(xs =>
      xs.map(x => globalThis[x.name] === x && x.name)))`));
  assert.deepEqual(actual, [constructors, factories]);
  return [constructors.length * factories.length, 0, 0];
}

async function execute() {
  const { mode, row, source } = packet;
  const { run, calls, constructible } = fresh(direct);
  const asyncScript = htmlDDAAsync(row);
  const printed = [];
  const rejected = [];
  if (asyncScript) {
    process.on("unhandledRejection", () => rejected.push("unhandled"));
    process.on("rejectionHandled", () => rejected.push("late handler"));
    run(`log => {
      Object.defineProperty(globalThis, "print", { value: (...args) => log(...args) });
    }`)((...args) => { printed.push(args); });
  }
  for (const [name, source] of packet.files) run(source, "harness/" + name);
  const required = htmlDDATyped(row) ? expectedTypedCalls(run) : expected;
  assert.deepEqual(calls(), [0, 0, 0]);
  assert.deepEqual(printed, []);
  run((mode === "strict" ? '"use strict";\n' : "") + source, row.path);
  if (direct) {
    assert.equal(run("obj.count === 2 && typeof require === 'undefined' && typeof process === 'undefined'"),true,row.path);
  }
  if (htmlDDAReflect(row)) {
    assert.equal(run("SOME_PRIMITIVE_VALUES.length === 22 && falseValues.length === 8 && " +
      "falseValues[7] === $262.IsHTMLDDA && value === falseValues[7]"), true, row.path);
  }
  // The realm drains its Promise jobs after evaluation. Include the host
  // rejection notifications before accepting the unique completion.
  if (asyncScript) {
    await new Promise(resolve => setImmediate(resolve));
    assert.deepEqual(rejected, [], row.path);
    assert.deepEqual(printed, [["Test262:AsyncTestComplete"]], row.path);
    await inspectRejection();
    assert.deepEqual(rejected, [], row.path);
  }
  const observed = calls();
  assert.deepEqual(observed, required);
  return { mode, path: row.path, constructible, calls: observed };
}

// Check the error-message premise and the two reactions separately.
// The original Script above runs with an untouched Promise prototype.
async function inspectRejection() {
  const { mode, row, source } = packet;
  const { run, calls } = fresh();
  const printed = [], reactions = [];
  run(`log => {
    Object.defineProperty(globalThis, "print", { value: (...args) => log(...args) });
  }`)((...args) => { printed.push(args); });
  for (const [name, text] of packet.files) run(text, "harness/" + name);
  run(`note => {
    const then = Promise.prototype.then;
    const stringify = Error.prototype.toString;
    const proto = TypeError.prototype;
    let n = 0;
    Promise.prototype.then = function (ok, bad) {
      const index = ++n;
      function wrap(handler, reject) {
        return function (v) {
          if (index === 1 && reject) {
            const message = Object.getOwnPropertyDescriptor(v, "message");
            const plain = !message || ("value" in message && typeof message.value === "string");
            const valid = Object.getPrototypeOf(v) === proto && v.constructor === TypeError &&
              v.toString === stringify && v.name === "TypeError" && plain &&
              typeof v.message === "string" && v.message.length <= Number.MAX_SAFE_INTEGER - 1024 &&
              stringify.call(v) === (v.message ? "TypeError: " + v.message : "TypeError");
            note(index, reject, valid);
          } else {
            note(index, reject, v === undefined);
          }
          return Reflect.apply(handler, undefined, [v]);
        };
      }
      return Reflect.apply(then, this, [wrap(ok, false), wrap(bad, true)]);
    };
  }`)((...args) => { reactions.push(args); });
  run((mode === "strict" ? '"use strict";\n' : "") + source, row.path);
  await new Promise(resolve => setImmediate(resolve));
  assert.deepEqual(reactions, [[1, true, true], [2, false, true]], row.path);
  assert.deepEqual(printed, [["Test262:AsyncTestComplete"]], row.path);
  assert.deepEqual(calls(), expected);
}

const result = packet.action === "probe" ? probe() : await execute();
process.stdout.write(JSON.stringify({ action: packet.action, verified: true, ...result }) + "\n");
