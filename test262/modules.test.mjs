import test from "node:test";
import assert from "node:assert/strict";
import { metadata } from "./inventory.mjs";
import { observe, route } from "./check.mjs";
import { observeModules } from "./modules.mjs";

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
