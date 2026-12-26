import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createContext, Script } from "node:vm";

// The controls are the very same strings that Lean checks. Count the
// observations separately so that they cannot contribute to coverage.
export function compareAssignments(harness) {
  const text = readFileSync(new URL("../tests/Test262AssignControls.lean", import.meta.url), "utf8");
  const cases = [...text.matchAll(/theorem (\w+) : checked (true|false) r#"([\s\S]*?)"# = (true|false) := by kernel_rfl/g)];
  assert.equal(cases.length, 20);
  for (const [file, total] of [
    ["Test262AssignArrayControls", 26],
    ["Test262ArrayControls", 32],
    ["Test262IsArrayControls", 24],
  ]) {
    const arrays = readFileSync(new URL("../tests/" + file + ".lean", import.meta.url), "utf8");
    const arrayCases = [...arrays.matchAll(/theorem (\w+) : checked r#"([\s\S]*?)"# = some (true|false) := by kernel_rfl/g)];
    assert.equal(arrayCases.length, total, file);
    for (const [, id, source, valid] of arrayCases) cases.push([null, id, "false", source, valid]);
  }
  let count = 0;
  for (const [, id, compare, source, valid] of cases) {
    for (const strict of [false, true]) {
      const ctx = createContext({}, { codeGeneration: { strings: false, wasm: false } });
      const helpers = ["assert.js", "sta.js"];
      if (compare === "true") helpers.push("compareArray.js");
      for (const name of helpers) {
        new Script(harness.get(name), { filename: name }).runInContext(ctx, { timeout: 1000 });
      }
      const text = (strict ? '"use strict";\n' : "") + source;
      const parse = () => new Script(text, { filename: id });
      if (id === "restricted_throw") {
        assert.equal(valid, "false");
        assert.throws(parse, SyntaxError, id);
      } else {
        const script = parse();
        const run = () => script.runInContext(ctx, { timeout: 1000 });
        if (valid === "true") assert.doesNotThrow(run, id);
        else {
          const expected = new Script("Test262Error").runInContext(ctx);
          assert.throws(run, e => e?.constructor === expected && e instanceof expected, id);
        }
      }
      count++;
    }
  }
  return count;
}
