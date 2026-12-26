import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import { join } from "node:path";
import { createContext, Script } from "node:vm";
import { axiomList, check } from "../tests/lean.mjs";

const modules = [
  "Syntax", "TextValue", "ValueLogic", "ValueInput", "ValueSource",
  "NumberValue", "NumberPrecision", "NumberOrder", "ValueDomain",
  "Test262DecimalGrid", "Test262DecimalRound", "Test262Decimal", "Test262Lex", "Test262LexFacts",
  "Test262Source", "Test262Syntax", "Test262Assert", "Test262Number", "Test262Positive",
  "TestNegativeGrammar", "TestNegativeLex", "TestNegative", "TestNegativeControls", "TestNegativeStrict",
  "TestNegativeTargetsLex", "TestNegativeTargetsGrammar", "TestNegativeTargetsRead",
  "TestNegativeTargets", "TestNegativeTargetsStrict",
];
const checks = ["Test262Tests", "Test262NumberTests", "TestNegativeTests", "TestNegativeTargetsTests",
  "Test262DecimalTests", "Test262LexTests"];
const profiles = {
  positive: { phase: "positive" },
  parse: { phase: "parse", namespace: "Negative" },
  assignment: { phase: "parse", namespace: "Negative.Targets" },
};

export function route(row, profile) {
  assert.ok(row, "target missing from the pinned inventory");
  assert.ok(Object.hasOwn(profiles, profile), "unknown proof profile " + profile);
  assert.equal(row.phase, profiles[profile].phase, row.path);
  assert.ok(row.flags.every(f => ["onlyStrict", "noStrict", "generated"].includes(f)), row.path);
  assert.deepEqual(row.harness, ["assert.js", "sta.js"], row.path);
  assert.deepEqual(row.includes, [], row.path);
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
    if (profile === "positive") {
      const [header, body] = split(source);
      writeFileSync(join(dir, id + ".header"), header);
      writeFileSync(join(dir, id + ".body"), body);
      statements.push(src("test262/Positive.lean").replaceAll("Case0", id));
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
        template = template.replace("true raw := Negative.rejects_sound (by rfl)", "true raw := sloppy.strict");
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
    assert.equal(gates.length, profile === "positive" ? 1 : row.modes.length, row.path);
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
    const proofs = [];
    const start = performance.now();
    for (let i = 0; i < cases.length; i += 8) {
      proofs.push(...batch(tools, cases.slice(i, i + 8), i));
    }
    const replayMs = Math.round(performance.now() - start);
    const engine = performance.now();
    let observations = 0;
    for (const c of cases) observations += observe(c, inventory.harness);
    return { proofs, replayMs, observations, engineMs: Math.round(performance.now() - engine) };
  });
}

export function suggest(inventory) {
  const candidates = [];
  for (const row of inventory.files.values()) {
    if (row.phase !== "positive" || row.includes.length ||
        !row.flags.every(f => ["onlyStrict", "noStrict", "generated"].includes(f))) continue;
    const [header, body] = split(inventory.read(row));
    if (/^\s*assert\b/.test(body)) candidates.push(JSON.stringify([row.path, header, body]));
  }
  const result = check({ modules }, ({ lean }) => {
    const out = lean("candidates", ["--run", "test262/Suggest.lean"], candidates.join("\n") + "\n");
    return { paths: out.trimEnd().split("\n").filter(Boolean).map(s => JSON.parse(s)) };
  });
  return result.paths;
}
