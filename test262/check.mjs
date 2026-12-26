import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import { join } from "node:path";
import { createContext, Script } from "node:vm";
import { compareObjects } from "../tests/compare-objects.mjs";
import { axiomList, check } from "../tests/lean.mjs";

const modules = [
  "Test262Reflexivity", "Syntax", "TextValue", "ValueLogic", "ValueInput", "ValueSource",
  "NumberValue", "NumberPrecision", "NumberOrder", "ValueDomain",
  "Test262DecimalGrid", "Test262DecimalRound", "Test262Decimal", "Test262Lex", "Test262LexFacts",
  "Test262Source", "Test262Syntax", "Test262Assert", "Test262Number", "Test262Positive",
  "TestNegativeGrammar", "TestNegativeLex", "TestNegative", "TestNegativeControls", "TestNegativeStrict",
  "TestNegativeTargetsLex", "TestNegativeTargetsGrammar", "TestNegativeTargetsRead",
  "TestNegativeTargets", "TestNegativeTargetsStrict", "TestNegativeNames", "TestNegativeNumerics",
  "TestNegativeHeader", "TestNegativeStrings",
  "ObjectModel", "ObjectKeys", "ObjectAccess", "ObjectRules", "ObjectBounds", "ObjectEffects", "ObjectFrame",
  "Test262PropertySyntax", "Test262PropertyHelper", "Test262PropertySites", "Test262Properties",
  "Test262PropertyResults", "Test262Methods", "Test262DecimalEquiv",
  "Test262Arrow", "Test262ConstructorSyntax", "Test262ConstructorValues", "Test262ConstructorCalls", "Test262Constructors",
];
const checks = ["Test262ReflexivityTests", "Test262Tests", "Test262NumberTests", "TestNegativeTests", "TestNegativeTargetsTests",
  "Test262DecimalTests", "Test262LexTests", "Test262DecimalExtraTests", "TestNegativeNamesTests", "TestNegativeNumericsTests",
  "Test262PropertyTests", "ObjectTests", "TestNegativeStringsTests", "Test262ConstructorTests"];
const profiles = {
  positive: { phase: "positive", template: "Positive" },
  properties: { phase: "positive", template: "Properties", includes: ["propertyHelper.js"] },
  constructors: { phase: "positive", template: "Constructors", includes: ["isConstructor.js"] },
  strings: { phase: "parse", namespace: "Negative.Strings" },
  numerics: { phase: "parse", namespace: "Negative.Numerics" },
  names: { phase: "parse", namespace: "Negative.Names" },
  parse: { phase: "parse", namespace: "Negative" },
  assignment: { phase: "parse", namespace: "Negative.Targets" },
};

export function route(row, profile) {
  assert.ok(row, "target missing from the pinned inventory");
  assert.ok(Object.hasOwn(profiles, profile), "unknown proof profile " + profile);
  assert.equal(row.phase, profiles[profile].phase, row.path);
  assert.ok(row.flags.every(f => ["onlyStrict", "noStrict", "generated"].includes(f)), row.path);
  const helpers = profiles[profile].includes ?? [];
  assert.deepEqual(row.harness, ["assert.js", "sta.js", ...helpers], row.path);
  assert.deepEqual(row.includes, helpers, row.path);
  assert.ok(row.modes.every(m => m === "strict" || m === "sloppy"), row.path);
  assert.equal(row.type, row.phase === "parse" ? "SyntaxError" : null, row.path);
}

function inputs(inventory, targets) {
  const cases = [], visited = new Set();
  assert.deepEqual(Object.keys(targets).sort(), Object.keys(profiles).sort());
  for (const [profile, paths] of Object.entries(targets)) {
    assert.deepEqual(paths, paths.toSorted(), "sort " + profile + " targets");
    for (const path of paths) {
      const row = inventory.files.get(path);
      assert.ok(!visited.has(path), "duplicate target " + path);
      visited.add(path);
      route(row, profile);
      const source = inventory.read(row);
      cases.push({ row, source, profile });
    }
  }
  return cases;
}

export function split(source) {
  const end = source.indexOf("---*/");
  assert.ok(end >= 0);
  return [source.slice(0, end + 5), source.slice(end + 5)];
}

// Only numeric indices and fixed, locally versioned templates enter Lean code.
// Each theorem checks bytes from separate data files, including the comments.
function batch({ dir, lean, src }, cases, offset) {
  const statements = [src("test262/Prelude.lean")];
  const audits = [];
  for (const [i, { row, source, profile }] of cases.entries()) {
    const id = "Case" + (offset + i);
    writeFileSync(join(dir, id + ".raw"), source);
    if (row.phase === "positive") {
      const [header, body] = split(source);
      writeFileSync(join(dir, id + ".header"), header);
      writeFileSync(join(dir, id + ".body"), body);
      statements.push(src("test262/" + profiles[profile].template + ".lean").replaceAll("Case0", id));
      audits.push([id + ".proved"]);
    } else {
      const code = src("test262/Negative.lean").split("\n").filter(line =>
        !["sloppy", "strict"].some(m => !row.modes.includes(m) &&
          (line.startsWith("theorem " + m + " ") || line === "#print axioms Case0." + m)));
      // A proven violation in the unmodified Script also witnesses a
      // violation after insertion of the strict directive. Strict-only
      // cases still require an independent check of the effective text.
      let template = code.join("\n");
      if (row.modes.length === 2) {
        template = template.replace("true raw := Negative.rejects_sound (by kernel_rfl)", "true raw := sloppy.strict");
      }
      statements.push(template.replaceAll("Case0", id)
        .replaceAll("Negative.", profiles[profile].namespace + "."));
      audits.push(row.modes.map(m => id + "." + m));
    }
  }
  writeFileSync(join(dir, "Replay.lean"), statements.join("\n"));
  const output = lean("batch-" + offset, ["./Replay.lean"], "", dir).trimEnd().split("\n");
  return receipts(cases, audits, output);
}

export function receipts(cases, audits, output) {
  let cursor = 0;
  const rows = cases.map(({ row, source, profile }, index) => {
    const gates = audits[index];
    assert.equal(gates.length, row.phase === "positive" ? 1 : row.modes.length, row.path);
    const audit = Object.fromEntries(gates.map(k => [k, axiomList(k, output[cursor++])]));
    const line = output[cursor++];
    assert.ok(line?.startsWith("source "), row.path);
    assert.equal(JSON.parse(line.slice(7)), source, "Lean source mismatch for " + row.path);
    return { path: row.path, sha256: row.sha256, profile, modes: row.modes, audit };
  });
  assert.equal(cursor, output.length, "unexpected Lean output");
  return rows;
}

// The observation phase only runs on reviewed, pinned sources that have
// already passed the proof checks. A VM context is not a security sandbox.
export function observe({ row, source }, harness) {
  for (const mode of row.modes) {
    const ctx = createContext();
    const filename = row.path;
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    for (const name of row.harness) {
      new Script(harness.get(name), { filename: "harness/" + name })
        .runInContext(ctx, { timeout: 1000 });
    }
    if (row.phase === "parse") {
      // A runtime exception can never count as a parse error.
      assert.throws(() => new Script(text, { filename }), SyntaxError, filename);
    } else {
      const script = new Script(text, { filename });
      script.runInContext(ctx, { timeout: 1000 });
    }
  }
  return row.modes.length;
}

export function verify(inventory, targets) {
  const cases = inputs(inventory, targets);
  return check({ modules, checks }, tools => {
    const proofs = [], profiles = {};
    const start = performance.now();
    for (const [name, rows] of Object.entries(Object.groupBy(cases, c => c.profile))) {
      const begin = performance.now();
      const variants = rows.reduce((n, c) => n + c.row.modes.length, 0);
      for (let i = 0; i < rows.length; i += 8) {
        const chunk = rows.slice(i, i + 8);
        try {
          proofs.push(...batch(tools, chunk, proofs.length));
        } catch (error) {
          console.error("Failed proof batch", name, chunk.map(c => c.row.path));
          throw error;
        }
      }
      profiles[name] = { files: rows.length, variants, replayMs: Math.round(performance.now() - begin) };
      console.error("Checked", name, profiles[name]);
    }
    const replayMs = Math.round(performance.now() - start);
    const engine = performance.now();
    let observations = 0;
    for (const c of cases) observations += observe(c, inventory.harness);
    const engineMs = Math.round(performance.now() - engine);
    // Individual Reflect operations are useful regression checks but never
    // enter the whole-source proof inventory or the engine-variant count.
    const objectChecks = compareObjects(tools.run, inventory.dir);
    return { proofs, profiles, replayMs, observations, engineMs, objectChecks };
  });
}

export function suggest(inventory) {
  const candidates = [];
  for (const row of inventory.files.values()) {
    if (!row.flags.every(f => ["onlyStrict", "noStrict", "generated"].includes(f))) continue;
    if (!["parse", "positive"].includes(row.phase)) continue;
    const negative = row.phase === "parse";
    if (negative && row.type !== "SyntaxError") continue;
    if (negative && row.includes.length) continue;
    const kind = negative ? row.modes[0] : Object.keys(profiles).find(name => {
      const { phase, includes = [] } = profiles[name];
      return phase === "positive" && includes.length === row.includes.length &&
        includes.every((x, i) => x === row.includes[i]);
    });
    if (!kind) continue;
    const [header, body] = split(inventory.read(row));
    if (kind === "positive" && !/^\s*assert\b/.test(body)) continue;
    candidates.push(JSON.stringify([row.path, kind, header, body]));
  }
  const result = check({ modules }, ({ lean }) => {
    const out = lean("candidates", ["--run", "test262/Suggest.lean"], candidates.join("\n") + "\n");
    const paths = Object.fromEntries(Object.keys(profiles).map(p => [p, []]));
    for (const line of out.trimEnd().split("\n").filter(Boolean)) {
      const [profile, path] = JSON.parse(line);
      route(inventory.files.get(path), profile);
      paths[profile].push(path);
    }
    return { paths };
  });
  return result.paths;
}
