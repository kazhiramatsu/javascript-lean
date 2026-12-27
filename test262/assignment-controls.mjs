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
    ["Test262JoinControls", 46], ["Test262JoinHookControls", 48], ["Test262JoinDispatchControls", 46],
    ["Test262ConcatControls", 50], ["Test262ConcatCopyControls", 50],
    ["Test262IsArrayControls", 24],
    ["Test262SpreadControls", 28],
    ["Test262LiteralControls", 32],
    ["Test262ArraySearchControls", 36],
    ["Test262SearchEffectsControls", 44],
    ["Test262CallbackControls", 66],
    ["Test262CallbackBranchControls", 42],
    ["Test262InheritedControls", 40],
    ["Test262YieldControls", 24],
  ]) {
    const arrays = readFileSync(new URL("../tests/" + file + ".lean", import.meta.url), "utf8");
    const arrayCases = [...arrays.matchAll(/theorem (\w+) : (?:checked|probe) r#"([\s\S]*?)"# = some (true|false) := by kernel_rfl/g)];
    assert.equal(arrayCases.length, total, file);
    for (const [, id, source, valid] of arrayCases) {
      const compare = file.startsWith("Test262Concat") && source.includes("compareArray");
      cases.push([null, id, String(compare), source, valid]);
    }
  }
  for (const [file, total] of [["Test262CopyControls", 36], ["Test262SuperControls", 26]]) {
    const copies = readFileSync(new URL("../tests/" + file + ".lean", import.meta.url), "utf8");
    const copyCases = [...copies.matchAll(/theorem (\w+) : checked (?:\(\.record )?\.(items|plain|properties|compare)\)? r#"([\s\S]*?)"# = some (true|false) := by kernel_rfl/g)];
    assert.equal(copyCases.length, total, file);
    for (const [, id, mode, source, valid] of copyCases) {
      cases.push([null, id, mode === "compare" ? "true" : mode, source, valid]);
    }
  }
  const bindings = readFileSync(new URL("../tests/Test262BindingControls.lean", import.meta.url), "utf8");
  const bindingCases = [...bindings.matchAll(/theorem (\w+) : checked (true|false) r#"([\s\S]*?)"# = some (true|false) := by kernel_rfl/g)];
  assert.equal(bindingCases.length, 41);
  for (const [, id, helpers, source, valid] of bindingCases) {
    cases.push([null, id, helpers === "true" ? "properties" : "false", source, valid]);
  }
  const closures = readFileSync(new URL("../tests/Test262BindingClosures.lean", import.meta.url), "utf8");
  const captures = [...closures.matchAll(/theorem (\w+) : accepted (true|false) r#"([\s\S]*?)"# = some false := by kernel_rfl/g)];
  assert.equal(captures.length, 8);
  for (const [, id, async, source] of captures) {
    cases.push([null, id, async === "true" ? "async" : "false", source, "reference"]);
  }
  for (const [file,total] of [
    ["Test262WriteControls",60], ["Test262IteratorControls",36],
    ["Test262DescriptorControls8",22],
    ["Test262DescriptorControls6",22], ["Test262DescriptorControls7",22],
    ["Test262DescriptorControls4",22], ["Test262DescriptorControls5",22],
    ["Test262DescriptorControls1",22], ["Test262DescriptorControls2",22], ["Test262DescriptorControls3",18],
  ]) {
    const writes = readFileSync(new URL("../tests/" + file + ".lean", import.meta.url), "utf8");
    const writeCases = [...writes.matchAll(/theorem (\w+) : checked \.(both|sloppy|strict) (true|false) r#"([\s\S]*?)"# = some (true|false) := by kernel_rfl/g)];
    assert.equal(writeCases.length, total, file);
    for (const [, id, mode, helpers, source, valid] of writeCases) {
      cases.push([null, id, helpers === "true" ? "properties" : "false", source, valid, mode]);
    }
  }
  let count = 0;
  for (const [, id, compare, source, valid, mode = "both"] of cases) {
    for (const strict of mode === "both" ? [false, true] : [mode === "strict"]) {
      const ctx = createContext({}, { codeGeneration: { strings: false, wasm: false } });
      const helpers = ["assert.js", "sta.js"];
      if (compare === "async") helpers.push("doneprintHandle.js");
      if (compare === "true") helpers.push("compareArray.js");
      if (compare === "properties") helpers.push("propertyHelper.js");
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
          const expected = new Script(valid === "reference" ? "ReferenceError" : "Test262Error").runInContext(ctx);
          assert.throws(run, e => e?.constructor === expected && e instanceof expected, id);
        }
      }
      count++;
    }
  }
  return count;
}
