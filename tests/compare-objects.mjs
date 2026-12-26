// Compare selected ordinary-object operations. Test262 input is optional
// and restricted to the recorded files from one revision. See the notes
// for which observations the Lean probes cover.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { createContext, runInContext } from "node:vm";

const bits = new DataView(new ArrayBuffer(8));
const bit = b => b ? "1" : "0";

function encode(x, ids) {
  if (typeof x === "number") {
    bits.setFloat64(0, x);
    return "num:" + bits.getBigUint64(0);
  }
  if (typeof x === "string") {
    return "str:" + Array.from({ length: x.length }, (_, i) => x.charCodeAt(i)).join(",");
  }
  if ((typeof x === "object" && x !== null) || typeof x === "symbol") {
    assert.ok(ids.has(x), "no name for identity");
    return ids.get(x);
  }
  if (typeof x === "bigint") return x + "n";
  return String(x);
}

function snapshot(ids, target, parent, key, receiver) {
  function own(obj) {
    const ext = Object.isExtensible(obj) ? "+" : "-";
    const d = Object.getOwnPropertyDescriptor(obj, key);
    if (!d) return ext + "~";
    const attrs = bit(d.enumerable) + bit(d.configurable);
    if ("value" in d) return ext + "d" + bit(d.writable) + attrs + "=" + encode(d.value, ids);
    return ext + "a" + bit(d.get) + bit(d.set) + attrs;
  }
  const extra = receiver !== target && typeof receiver === "object" && receiver !== null;
  return [own(target), parent ? own(parent) : "_", extra ? own(receiver) : "_"].join("/");
}

function observe(label, op, ids, target, parent, key, receiver, rhs, events, invoke, errorValue) {
  const capture = () => snapshot(ids, target, parent, key, receiver);
  const before = capture();
  let result;
  try {
    result = "return:" + encode(invoke(), ids);
  } catch (error) {
    result = "throw:" + errorValue(error);
  }
  return [label, op, encode(key, ids), encode(receiver, ids), encode(rhs, ids),
    before, result, capture(), events.join("|") || "_"].join("\t");
}

function keyRow(label, keys, ids) {
  return [label, "ownKeys", keys.map(k => encode(k, ids)).join("/") || "_"].join("\t");
}

// Each operation gets a fresh heap. Both symbols share their description.
const left = Symbol("probe"), right = Symbol("probe");
const symbols = [[left, "sym:1"], [right, "sym:2"]];
function fixed(profile, inherited, recv, key, op, rhsIndex) {
  const proto = {};
  const target = inherited ? Object.create(proto) : {};
  const other = {};
  const ids = new Map([[target, "obj:0"], [proto, "obj:1"], [other, "obj:2"], ...symbols]);
  const events = [];
  function callback(id, receiver, args) {
    events.push([id, encode(receiver, ids), ...args.map(a => encode(a, ids))].join(":"));
    if (profile >= 6 && profile <= 8) {
      Object.defineProperty(target, key, {
        value: right, enumerable: true, writable: true, configurable: true,
      });
    }
    if (profile === 6) throw left;
    if (profile === 7) throw new TypeError("after updating target");
    return id === 11 ? receiver : false;
  }
  function get(...args) { return callback(11, this, args); }
  function set(...args) { return callback(12, this, args); }
  const descriptors = [
    undefined,
    { value: 42, writable: true, enumerable: true, configurable: true },
    { value: 42, enumerable: true },
    { get, configurable: true },
    { set, configurable: true },
    { get: undefined, set: undefined },
  ];
  const entry = profile < descriptors.length ? descriptors[profile] : { get, set, configurable: true };
  if (entry) Object.defineProperty(inherited ? proto : target, key, entry);
  if (profile === 9 && inherited) Object.defineProperty(target, key, { value: -0 });
  if (recv === 3) Object.defineProperty(other, key, { value: 43, configurable: true });
  if (recv === 4) Object.defineProperty(other, key, { value: 43, writable: true });
  if (recv === 5) Object.defineProperty(other, key, {
    get() { assert.fail("receiver getter invoked"); },
    set() { assert.fail("receiver setter invoked"); },
    configurable: true,
  });
  if (recv === 2 || recv === 4) Object.preventExtensions(other);
  const receiver = [target, other, other, other, other, other, false, "😀", left, undefined, proto][recv];
  const value = [42, -0, other, right][rhsIndex];
  const label = ["fixed", profile, bit(inherited), recv].join("/");
  return observe(label, op, ids, target, inherited && proto, key, receiver, value, events, () => {
    if (op === "get") return Reflect.get(target, key, receiver);
    if (op === "set") return Reflect.set(target, key, value, receiver);
    assert.equal(target, receiver);
    return target[key] = value;
  }, error => {
    if (error === left) return encode(error, ids);
    if (error instanceof TypeError) return "TypeError";
    throw error;
  });
}

function* fixedRows() {
  for (let profile = 0; profile < 10; profile++) {
    for (const inherited of [false, true]) {
      for (let recv = 0; recv < 11; recv++) {
        for (const key of ["x", "\uD800", left]) {
          yield fixed(profile, inherited, recv, key, "get");
          for (let i = 0; i < 4; i++) {
            yield fixed(profile, inherited, recv, key, "set", i);
            if (recv === 0) yield fixed(profile, inherited, recv, key, "strict", i);
          }
        }
      }
    }
  }
  const ids = new Map(symbols);
  const order = [right, "01", "4294967295", "10", "2", "-0", "0", "\uD800", "4294967294", left, "a"];
  function create() { return Object.fromEntries(order.map(k => [k, 42])); }
  const a = create(), b = create();
  yield keyRow("fixed/order", Reflect.ownKeys(a), ids);
  delete a["01"];
  a["01"] = a["-0"] = undefined;
  yield keyRow("fixed/reinsert", Reflect.ownKeys(a), ids);
  delete b[right];
  b[right] = undefined;
  yield keyRow("fixed/symbol", Reflect.ownKeys(b), ids);
}

// Bootstrap only the exact helpers of the pinned cases, once in a fresh
// context per run. No test source text is vendored or evaluated in Lean.
function loadSelected(root) {
  const manifest = JSON.parse(readFileSync(new URL("./object-test262.json", import.meta.url), "utf8"));
  const files = new Map();
  for (const [name, digest] of Object.entries(manifest.files)) {
    assert.match(name, /^(harness|test\/built-ins\/Reflect\/(get|set|ownKeys))\/[\w-]+\.js$/);
    const bytes = readFileSync(join(root, name));
    assert.equal(createHash("sha256").update(bytes).digest("hex"), digest, name);
    files.set(name, bytes.toString("utf8"));
  }
  return { revision: manifest.revision, files };
}

// These particular cases all have distinct symbol descriptions inside
// each operation. The fixed cases above exercise the same-description case.
function nameSymbol(ids, value) {
  if (typeof value !== "symbol") return;
  const tag = new Map([["1", 1], ["a", 2], ["z", 3]]).get(value.description);
  assert.ok(tag);
  ids.set(value, "sym:" + tag);
}

function observeReflect(realm, path, rows) {
  const op = path.split("/")[0];
  const original = realm.Reflect[op];
  let index = 0;
  realm.Reflect[op] = function (...args) {
    const label = "test262/" + path + "#" + index++;
    const invoke = () => Reflect.apply(original, this, args);
    const [target, key] = args;
    const ids = new Map([[target, "obj:0"]]);
    if (op === "ownKeys") {
      const keys = invoke();
      for (const k of keys) nameSymbol(ids, k);
      rows.push(keyRow(label, keys, ids));
      return keys;
    }
    nameSymbol(ids, key);
    const proto = Object.getPrototypeOf(target);
    const parent = proto === realm.Object.prototype ? null : proto;
    const recvIndex = op === "set" ? 3 : 2;
    const receiver = args.length > recvIndex ? args[recvIndex] : target;
    const value = op === "set" ? args[2] : undefined;
    if (parent) ids.set(parent, "obj:1");
    if (receiver !== target && typeof receiver === "object") ids.set(receiver, "obj:2");
    let result, thrown;
    rows.push(observe(label, op, ids, target, parent, key, receiver, value, [],
      () => result = invoke(), error => {
        if (!(error instanceof realm.Test262Error)) throw error;
        thrown = error;
        return "obj:9";
      }));
    if (thrown) throw thrown;
    return result;
  };
}

function runTest(files, name, strict, rows) {
  const context = createContext(Object.create(null), {
    codeGeneration: { strings: false, wasm: false },
  });
  function load(path, prelude = "") {
    assert.ok(files.has(path), path);
    runInContext(prelude + files.get(path), context, { filename: path, timeout: 2000 });
  }
  load("harness/sta.js");
  load("harness/assert.js");
  const body = files.get(name);
  assert.doesNotMatch(body, /^flags:/m);
  const includes = /^includes: \[(\w+\.js)\]$/m.exec(body);
  if (includes) load("harness/" + includes[1]);
  if (rows) {
    const realm = runInContext("({ Reflect, Object, Test262Error })", context);
    observeReflect(realm, name.slice("test/built-ins/Reflect/".length), rows);
  }
  load(name, strict ? '"use strict";\n' : "");
}

function selected(root, expected) {
  const { revision, files } = loadSelected(root);
  const names = [...files.keys()].filter(k => k.startsWith("test/"));
  let scripts = 0;
  for (const strict of [false, true]) {
    const rows = [];
    for (const name of names) {
      runTest(files, name, strict, null);
      scripts++;
      const previous = rows.length;
      runTest(files, name, strict, rows);
      assert.ok(rows.length > previous, name);
    }
    assert.equal(rows.length, expected.length);
    rows.forEach((line, i) => assert.equal(line, expected[i], expected[i].split("\t")[0]));
  }
  return { revision, files: names.length, scripts, instrumentedReplays: scripts,
    operationSites: expected.length, comparisons: expected.length * 2 };
}

export function compareObjects(run, test262Root) {
  const modeled = run("ObjectCases", []);
  let matches = 0, callbacks = 0, mutations = 0, throws = 0;
  const counts = { get: 0, set: 0, strict: 0, ownKeys: 0 };
  for (const line of fixedRows()) {
    assert.equal(line, modeled[matches], "ordinary objects case " + matches);
    const [, op, , , , before, completion, after, event] = line.split("\t");
    counts[op]++;
    if (event && event !== "_") callbacks++;
    if (before !== after) mutations++;
    if (completion?.startsWith("throw:")) throws++;
    matches++;
  }
  assert.ok(callbacks > 0 && mutations > 0 && throws > 0);
  const suite = modeled.slice(matches);
  assert.equal(suite.length, 32);
  assert.ok(suite.every(line => line.startsWith("test262/") && !line.includes("incomplete")));
  const test262 = test262Root ? selected(test262Root, suite) : null;
  return { matches, counts, callbacks, mutations, throws, test262 };
}
