import test from "node:test";
import assert from "node:assert/strict";
import { metadata, sha256 } from "./inventory.mjs";
import { observe, receipts, route } from "./check.mjs";
import { dependenciesFor, graphSources, observeModules } from "./modules.mjs";

const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
function sample(phase, body, dependency, type = "SyntaxError") {
  const source = "/*---\nflags: [module]\nnegative:\n  phase: " + phase + "\n  type: " + type + "\n---*/\n" + body;
  const row = metadata(source, "test/language/module/root.js");
  const dependencies = dependency === undefined ? [] : [{ specifier: "./a.js", source: dependency }];
  return { row, source, dependencies };
}

test("module syntax gets its own goal without a Script directive", () => {
  const bad = sample("parse", "class await {}");
  route(bad.row, "moduleErrors");
  assert.throws(() => route({ ...bad.row, flags: [] }, "moduleErrors"));
  assert.throws(() => route(bad.row, "parse"));
  assert.throws(() => observe(bad, helpers));
  assert.equal(observeModules([bad], helpers), 1);
  assert.throws(() => observeModules([sample("parse", "export default await null;")], helpers));
});

test("link and runtime profiles require exact module flags, helpers and exception types", () => {
  const { row } = sample("resolution", "import './a.js';", "break;");
  const runtime = sample("runtime", "throw new TypeError();", undefined, "TypeError").row;
  route(row, "resolution");
  route(runtime, "moduleRuntime");
  route({ ...row, flags: ["module", "raw"], harness: [] }, "resolution");
  assert.throws(() => route({ ...row, flags: ["module", "raw"] }, "resolution"));
  assert.throws(() => route(runtime, "runtime"));
  assert.throws(() => route(row, "moduleRuntime"));
  assert.throws(() => route({ ...row, type: "ReferenceError" }, "resolution"));
  assert.throws(() => route({ ...runtime, type: "Unrecognized" }, "moduleRuntime"));
  for (const update of [{ flags: [] }, { flags: ["module", "async"] }, { modes: ["strict"] },
    { includes: ["other.js"] }, { harness: [] }]) {
    assert.throws(() => route({ ...row, ...update }, "resolution"));
    assert.throws(() => route({ ...runtime, ...update }, "moduleRuntime"));
  }
});

test("dependency lists bind names and exact source bytes to the root and to the pinned tree", () => {
  const c = sample("resolution", 'import {x} from "./a.js";');
  c.profile = "resolution";
  const record = (name, text) => {
    const path = "test/language/module/" + name;
    return [path, { path, sha256: sha256(text), text }];
  };
  const inventory = {
    auxiliary: new Map([record("child_FIXTURE.js", "export const y = 1;\r\n")]),
    files: new Map([record("a.js", "export * from './child_FIXTURE.js';")]), read: r => r.text,
  };
  const names = ["./a.js", "./child_FIXTURE.js"];
  for (const invalid of [undefined, names.toReversed(), [...names, names[1]], ["./root.js"],
    ["../a.js"], ["/a.js"], ["./other.js"], ["./dir/a.js"], ["./a.js\n"], ["a.js"]]) {
    assert.throws(() => dependenciesFor(inventory, c.row, invalid));
  }
  c.dependencies = dependenciesFor(inventory, c.row, names);
  const pairs = graphSources(c);
  const check = echo => receipts([c], [["Case0.module"]], [
    "'Case0.module' depends on axioms: [propext]", "source " + JSON.stringify(echo),
  ])[0];
  const proof = check(pairs);
  assert.equal(proof.dependencies.length, 2);
  assert.deepEqual(proof.dependencies[1], { specifier: names[1],
    path: "test/language/module/child_FIXTURE.js", sha256: sha256("export const y = 1;\r\n") });
  for (const invalid of [c.source, pairs.slice(1), pairs.slice(0, 2), pairs.toReversed(),
    [["./other.js", c.source], ...pairs.slice(1)],
    [...pairs.slice(0, 2), [names[1], pairs[2][1].replace("\r", "")]], [...pairs, pairs[2]]]) {
    assert.throws(() => check(invalid));
  }
});

test("construction, linking and evaluation failures are not interchangeable", () => {
  const link = 'import {x} from "./a.js"; throw new TypeError();';
  const root = 'throw new SyntaxError();';
  const specs = [
    sample("resolution", link, "export const y = 0;"),
    sample("resolution", link, "break;"),
    sample("runtime", root),
    sample("runtime", link, "export const x = 0;", "TypeError"),
    sample("runtime", 'await import("./a.js");', "throw new RangeError();", "RangeError"),
  ];
  assert.equal(observeModules(specs, helpers), specs.length);
  for (const c of [
    sample("resolution", "class await {}"),
    sample("resolution", root),
    sample("resolution", link),
    sample("runtime", link, "break;"),
    sample("runtime", root, undefined, "ReferenceError"),
    sample("parse", root),
    sample("parse", link, "break;"),
  ]) assert.throws(() => observeModules([c], helpers));
});
