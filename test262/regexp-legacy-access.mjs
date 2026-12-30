import assert from "node:assert/strict";
import { Script } from "node:vm";

import { scriptContext } from "./realm.mjs";

// This is a capability probe for the pinned TC39 Stage 3 proposal.
// It does not classify an original Test262 script as passed or failed.
export const regExpLegacyAccessRevision = "e4257f8e83c4d4b648ef1b6150c01ba5938def37";
const base = "test/annexB/built-ins/RegExp/";
const groups = {
  index: Array.from({ length: 9 }, (_, i) => "$" + (i + 1)),
  input: ["input", "$_"],
  lastMatch: ["lastMatch", "$&"],
  lastParen: ["lastParen", "$+"],
  leftContext: ["leftContext", "$`"],
  rightContext: ["rightContext", "$'"],
};
const modes = ["sloppy", "strict"];
const receivers = [
  "descriptor", "instance", "prototype", "undefined", "null", "object",
  "yes", "no", "zero", "one", "text",
];
const terms = {
  "prop-desc": "descriptor",
  "this-not-regexp-constructor": "direct",
  "this-cross-realm-constructor": "foreign",
  "this-subclass-constructor": "subclass",
};

function expectations() {
  const cases = new Map();
  for (const [group, fields] of Object.entries(groups)) {
    for (const [file, kind] of Object.entries(terms)) {
      const expected = [];
      for (const key of fields) {
        const input = group === "input";
        if (kind === "descriptor") {
          expected.push([key, "descriptor", input ? "accessor:get/set" : "accessor:get"]);
          expected.push([key, "enumerable", "false"], [key, "configurable", "true"],
            [key, "visible", "false"], [key, "deleted", "true"]);
        } else {
          for (const op of input ? ["get", "set"] : ["get"]) {
            if (kind === "direct") {
              expected.push([key, op + ".type", "function"]);
              for (const which of receivers) expected.push([key, op + "." + which, "local:TypeError"]);
            } else {
              expected.push([key, op + "." + kind, "local:TypeError"]);
            }
          }
        }
      }
      cases.set(base + "legacy-accessors/" + group + "/" + file + ".js", expected);
    }
  }
  const compile = base + "prototype/compile/";
  cases.set(compile + "this-cross-realm-instance.js", [
    ["compile", "local/foreign", "local:TypeError"],
    ["compile", "foreign/local", "foreign:TypeError"],
    ["compile", "foreign/foreign", "same"],
  ]);
  cases.set(compile + "this-subclass-instance.js", [
    ["compile", "derived", "local:TypeError"],
    ["compile", "borrowed", "local:TypeError"],
  ]);
  return cases;
}

const table = expectations();
export const regExpLegacyAccessPaths = Object.freeze(Array.from(table.keys()));
export function regExpLegacyAccessExpected(path) {
  const rows = table.get(path);
  assert.ok(rows, "unknown RegExp legacy path");
  return rows.map(row => row.slice());
}

// Only this fixed source executes in the two ordinary realms. The
// receiver used by an accessor is separate from the owning constructor.
const inspect = String.raw`
(function (plan, foreign) {
  const other = foreign.RegExp;
  const local = new RegExp("");
  const remote = new other("");
  class Derived extends RegExp {}
  const derived = new Derived("");
  const receivers = {
    instance: local, prototype: RegExp.prototype, undefined: undefined,
    "null": null, object: {}, yes: true, no: false, zero: 0, one: 1, text: "string",
  };
  function record(attempt, identity) {
    try {
      const value = attempt();
      if (identity !== undefined && value === identity) return "same";
      return "return:" + (value === null ? "null" : typeof value);
    } catch (e) {
      if (e && e.constructor === TypeError) return "local:TypeError";
      if (e && e.constructor === foreign.TypeError) return "foreign:TypeError";
      return "other:throw";
    }
  }
  function compile(action) {
    if (typeof RegExp.prototype.compile !== "function" ||
        typeof other.prototype.compile !== "function") return "missing";
    switch (action) {
      case "local/foreign": return record(() => RegExp.prototype.compile.call(remote), remote);
      case "foreign/local": return record(() => other.prototype.compile.call(local), local);
      case "foreign/foreign": return record(() => remote.compile(), remote);
      case "derived": return record(() => derived.compile(), derived);
      case "borrowed": return record(() => RegExp.prototype.compile.call(derived), derived);
      default: throw new Error("invalid compile check");
    }
  }
  function observe(key, action) {
    if (key === "compile") return compile(action);
    const desc = Object.getOwnPropertyDescriptor(RegExp, key);
    if (desc === undefined) return "missing";
    switch (action) {
      case "descriptor":
        if (Object.hasOwn(desc, "value")) return "data";
        if (typeof desc.get !== "function") return "missing:get";
        return desc.set === undefined ? "accessor:get" :
          typeof desc.set === "function" ? "accessor:get/set" : "invalid:set";
      case "enumerable": return String(desc.enumerable);
      case "configurable": return String(desc.configurable);
      case "visible": {
        for (const name in RegExp) {
          if (name === key && Object.hasOwn(RegExp, name)) return "true";
        }
        return String(Object.prototype.propertyIsEnumerable.call(RegExp, key));
      }
      case "deleted":
        Reflect.deleteProperty(RegExp, key);
        return String(!Object.hasOwn(RegExp, key));
    }
    const [op, who] = action.split(".");
    if (who === "type") return typeof desc[op];
    if (typeof desc[op] !== "function") return "missing:" + op;
    if (who === "foreign") return record(() => op === "get" ?
      Reflect.get(RegExp, key, other) : Reflect.set(RegExp, key, "", other));
    if (who === "subclass") return record(() => {
      if (op === "get") return Derived[key];
      return (Derived[key] = "");
    });
    if (who === "descriptor") return record(() => desc[op]());
    if (!Object.hasOwn(receivers, who)) throw new Error("invalid receiver");
    return record(() => desc[op].call(receivers[who]));
  }
  return plan.map(([key, op]) => [key, op, observe(key, op)]);
})(plan, foreign)
`;

const options = () => ({ codeGeneration: { strings: false, wasm: false } });

export function observeRegExpLegacyAccess() {
  const scripts = modes.map(mode => new Script((mode === "strict" ? '"use strict";\n' : "") + inspect));
  const observations = {};
  for (const [path, rows] of table) {
    const pair = {};
    for (const [index, mode] of modes.entries()) {
      const context = scriptContext(options());
      context.foreign = new Script("globalThis").runInContext(scriptContext(options()), { timeout: 1000 });
      context.plan = rows.map(([key, operation]) => [key, operation]);
      const result = scripts[index].runInContext(context, { timeout: 2000 });
      pair[mode] = result.map(row => Array.from(row));
    }
    observations[path] = pair;
  }
  return { proposal: regExpLegacyAccessRevision, node: process.versions.node, observations };
}

export function regExpLegacyAccessStatus(report, path) {
  assert.equal(report.proposal, regExpLegacyAccessRevision, "wrong proposal revision");
  assert.match(report.node, /^\d+\.\d+\.\d+(?:[-+].+)?$/);
  const expected = regExpLegacyAccessExpected(path);
  const pair = report.observations[path];
  assert.deepEqual(Object.keys(pair).sort(), modes);
  const differences = [];
  for (const mode of modes) {
    const rows = pair[mode];
    assert.equal(rows.length, expected.length, "incomplete legacy observations");
    for (const [i, [key, operation, want]] of expected.entries()) {
      const row = rows[i];
      assert.ok(Array.isArray(row) && row.length === 3);
      assert.equal(row[0], key);
      assert.equal(row[1], operation);
      assert.equal(typeof row[2], "string");
      if (row[2] !== want) differences.push({ mode, key, operation, expected: want, actual: row[2] });
    }
  }
  return { matches: differences.length === 0, differences };
}
