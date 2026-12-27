import { meter } from "./replay-graph.mjs";
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createContext, Script } from "node:vm";
import { modes, pin } from "./inventory.mjs";
import { assignment, collect, dependencyReceipts, environment, plan, validate } from "./parts.mjs";
import { compareAssignments } from "./assignment-controls.mjs";
import { dependenciesFor, graphSources, observeModules } from "./modules.mjs";
import { observeAsync } from "./jobs.mjs";
import { compareProxies } from "../tests/proxy-controls.mjs";
import { compareObjects } from "../tests/compare-objects.mjs";
import { axiomList, check } from "../tests/lean.mjs";

const graphInputs = JSON.parse(readFileSync(new URL("module-inputs.json", import.meta.url)));
const modules = [
  "Test262Reflexivity", "Syntax", "TextValue", "ValueLogic", "ValueInput", "ValueSource",
  "NumberValue", "NumberPrecision", "NumberOrder", "ValueDomain",
  "Test262DecimalGrid", "Test262DecimalRound", "Test262Decimal", "Test262Lex", "Test262LexFacts",
  "Test262Source", "Test262Syntax", "Test262Assert", "Test262Number", "Test262Positive",
  "TestNegativeGrammar", "TestNegativeLex", "TestNegative", "TestNegativeControls", "TestNegativeStrict",
  "TestNegativeTargetsLex", "TestNegativeTargetsGrammar", "TestNegativeTargetsRead",
  "TestNegativeTargets", "TestNegativeTargetsStrict", "TestNegativeNames", "TestNegativeNumerics",
  "TestNegativeHeader", "TestNegativeStrings", "TestNegativeRegExp",
  "TestNegativeParameters", "TestNegativeBindingRead", "TestNegativeBindings",
  "TestNegativeClassGrammar", "TestNegativeClassRead", "TestNegativeClasses",
  "TestNegativeScopeGrammar", "TestNegativeScopeRead", "TestNegativeScopes",
  "TestNegativeModuleGrammar", "TestNegativeModuleLex", "TestNegativeModuleItems",
  "TestNegativeModuleRead", "TestNegativeModules",
  "TestNegativeBlockGrammar", "TestNegativeBlockRead", "TestNegativeBlocks",
  "TestNegativeUnicodeTables", "TestNegativeUnicodeRead", "TestNegativeUnicodeSets",
  "TestNegativeIterationGrammar", "TestNegativeIterationLex", "TestNegativeIterationPatterns", "TestNegativeIterationHeads", "TestNegativeIterations",
  "TestNegativeFunctionGrammar", "TestNegativeFunctionRead", "TestNegativeFunctionBodies", "TestNegativeFunctionSyntax", "TestNegativeFunctionTargets", "TestNegativeFunctionEdges", "TestNegativeFunctions",
  "Test262RuntimeLex", "Test262RuntimeSyntax", "Test262RuntimeParse", "Test262RuntimeEnv",
  "Test262RuntimeDynamic", "Test262RuntimeStep", "Test262Runtime",
  "TestNegativeImportLex", "TestNegativeImportGrammar", "TestNegativeImportRead", "TestNegativeImports",
  "ObjectModel", "ObjectKeys", "ObjectAccess", "ObjectRules", "ObjectBounds", "ObjectEffects", "ObjectFrame",
  "Test262PropertySyntax", "Test262PropertyHelper", "Test262PropertySites", "Test262Properties",
  "Test262PropertyResults", "Test262Methods", "Test262Globals", "Test262DecimalEquiv",
  "Test262ClassLex", "Test262ClassSyntax", "Test262ClassRead", "Test262ClassParse",
  "Test262ClassScale", "Test262ClassPrivate", "Test262ClassError", "Test262ClassCall",
  "Test262ClassGenerator", "Test262ClassInit",
  "Test262Class", "Test262ClassOrder", "Test262ClassBudget", "Test262ClassAccessors",
  "Test262ClassAbrupt", "Test262ClassGeneratorLaws",
  "Test262ClassProbe", "Test262ClassPropertyRead", "Test262ClassProperties", "Test262ClassPropertyLaws",
  "Test262ConstantNumbers", "Test262ConstantSyntax", "Test262ConstantSites", "Test262ConstantProbe", "Test262Constants",
  "Test262Arrow", "Test262ConstructorSyntax", "Test262ConstructorValues", "Test262ConstructorCalls", "Test262Constructors",
  "Test262DirectConstructors",
  "Test262AsyncPromise", "Test262AsyncSyntax", "Test262AsyncExec", "Test262AsyncHost",
  "Test262AsyncRead", "Test262Async", "Test262AsyncOrder",
  "Test262ModuleSyntax", "Test262ModuleRead", "Test262ModuleSource", "Test262ModuleLoad",
  "Test262ModuleResolve", "Test262ModuleLink", "Test262ModuleAwait", "Test262ModuleExec", "Test262Module",
  "Test262AsyncGenData", "Test262AsyncGenExec", "Test262AsyncGenRead", "Test262AsyncGenParse",
  "Test262AsyncGen", "Test262AsyncGenOrder", "Test262AsyncGenDelegate",
  "ObjectAssignPlan", "ObjectAssignTrace", "ObjectAssign", "ObjectAssignOrder",
  "ObjectAssignOrdinary", "ObjectAssignFrame", "ObjectAssignBox",
  "Test262AssignSyntax", "Test262AssignInputs", "Test262AssignRead",
  "Test262AssignRealm", "Test262AssignExec", "Test262Assign",
  "ObjectProxyChecks", "ObjectProxyDispatch", "ObjectProxySet", "ObjectProxyAssign",
  "ObjectPrototypeWalk", "ObjectPrototype", "ObjectPrototypeAPI",
  "Test262AssignProxyRead", "Test262AssignProxyRealm", "Test262AssignProxy",
  "ObjectArrayLength", "ObjectArrayTrim", "ObjectArrayBlock", "ObjectArrayWrite", "ObjectArrayAssign",
  "Test262AssignArrayRead", "Test262AssignArrayRealm", "Test262AssignArray",
  "ObjectArrayIndex", "ObjectArrayCreate", "Test262ArraySyntax", "Test262ArrayInputs",
  "Test262ArrayRead", "Test262ArrayRealm", "Test262ArrayStep", "Test262ArrayLaws",
  "Test262ArrayRange", "Test262Array",
  "Test262Reaction", "Test262AsyncCloseRules", "Test262AsyncCloseModel", "Test262AsyncCloseExec",
  "Test262AsyncCloseRead", "Test262AsyncClosePost", "Test262AsyncClose", "Test262AsyncCloseFrame",
  "ObjectIsArray", "ObjectIsArrayPath", "Test262IsArrayRead", "Test262IsArrayRealm",
  "Test262IsArray",
];
const checks = [
  "ObjectIsArrayAudit", "Test262IsArrayAudit", "Test262IsArrayControls", "Test262IsArrayBoundary",
  "Test262AsyncCloseTests",
  "ObjectArrayCreateAudit", "Test262ArrayAudit", "Test262ArrayControls", "Test262ArrayBoundary",
  "Test262ReflexivityTests", "Test262Tests", "Test262NumberTests", "TestNegativeTests", "TestNegativeTargetsTests",
  "Test262DecimalTests", "Test262LexTests", "Test262DecimalExtraTests", "TestNegativeNamesTests", "TestNegativeNumericsTests",
  "Test262PropertyTests", "ObjectTests", "TestNegativeStringsTests", "Test262ConstructorTests",
  "TestNegativeRegExpTests", "TestNegativeImportsTests", "Test262ClassTests", "Test262GlobalTests", "Test262ConstantTests",
  "TestNegativeBindingsTests", "TestNegativeClassesTests", "Test262ClassPropertyTests",
  "Test262AsyncGenTests", "TestNegativeBlocksTests",
  "TestNegativeUnicodeSetsTests", "Test262ModuleTests",
  "TestNegativeIterationsTests",
  "TestNegativeFunctionsTests",
  "Test262DirectConstructorTests", "TestNegativeModulesTests", "Test262AsyncTests", "TestNegativeScopesTests", "Test262RuntimeTests",
  "ObjectAssignAudit", "Test262AssignAudit", "Test262AssignControls",
  "ObjectProxyAudit", "ObjectPrototypeAudit", "Test262AssignProxyAudit", "ObjectProxyControls",
  "ObjectArrayAudit", "Test262AssignArrayAudit", "Test262AssignArrayBoundary", "Test262AssignArrayControls"];
const profiles = {
  positive: { phase: "positive", template: "Positive" },
  classes: { phase: "positive", template: "Class" },
  properties: { phase: "positive", template: "Properties", includes: ["propertyHelper.js"] },
  classProperties: { phase: "positive", template: "ClassProperty", includes: ["propertyHelper.js"] },
  constants: { phase: "positive", template: "Constants", includes: ["propertyHelper.js"] },
  directConstructors: { phase: "positive", template: "DirectConstructors" },
  constructors: { phase: "positive", template: "Constructors", includes: ["isConstructor.js"] },
  assign: { phase: "positive", template: "Assign" },
  assignCompare: { phase: "positive", template: "AssignCompare", includes: ["compareArray.js"] },
  arrayScript: { phase: "positive", template: "ArrayScript" },
  asyncClose: { phase: "positive", template: "AsyncClose" },
  isArrayScript: { phase: "positive", template: "IsArrayScript" },
  assignArray: { phase: "positive", template: "AssignArray" },
  assignProxy: { phase: "positive", template: "AssignProxy" },
  assignProxyCompare: { phase: "positive", template: "AssignProxyCompare", includes: ["compareArray.js"] },
  async: { phase: "positive", template: "Async" },
  asyncGen: { phase: "positive", template: "AsyncGen" },
  runtime: { phase: "runtime" },
  blocks: { phase: "parse", namespace: "Negative.BlockErrors" },
  unicodeSets: { phase: "parse", namespace: "Negative.UnicodeSets" },
  iterations: { phase: "parse", namespace: "Negative.IterationErrors" },
  functions: { phase: "parse", namespace: "Negative.FunctionErrors" },
  scopes: { phase: "parse", namespace: "Negative.Scopes" },
  resolution: { phase: "resolution", template: "Module" },
  moduleRuntime: { phase: "runtime", template: "Module" },
  moduleErrors: { phase: "parse", template: "ModuleErrors" },
  classErrors: { phase: "parse", namespace: "Negative.Classes" },
  imports: { phase: "parse", namespace: "Negative.Imports" },
  regexp: { phase: "parse", namespace: "Negative.RegExp" },
  bindings: { phase: "parse", namespace: "Negative.Bindings" },
  strings: { phase: "parse", namespace: "Negative.Strings" },
  numerics: { phase: "parse", namespace: "Negative.Numerics" },
  names: { phase: "parse", namespace: "Negative.Names" },
  parse: { phase: "parse", namespace: "Negative" },
  assignment: { phase: "parse", namespace: "Negative.Targets" },
};

const errors = Object.freeze({
  SyntaxError: "syntaxError", ReferenceError: "reference", EvalError: "eval", Test262Error: "test",
  TypeError: "typeError", RangeError: "range", URIError: "uri",
});

export function route(row, profile) {
  assert.ok(row, "target missing from the pinned inventory");
  assert.ok(Object.hasOwn(profiles, profile), "unknown proof profile " + profile);
  assert.equal(row.phase, profiles[profile].phase, row.path);
  if (profile === "resolution" || profile === "moduleRuntime") {
    assert.ok(row.flags.includes("module") && row.flags.every(f => f === "module" || f === "raw"), row.path);
    const raw = row.flags.includes("raw");
    assert.deepEqual(row.harness, raw ? [] : ["assert.js", "sta.js"], row.path);
    assert.deepEqual(row.includes, [], row.path);
    assert.deepEqual(row.modes, ["module"], row.path);
    if (profile === "resolution") assert.equal(row.type, "SyntaxError");
    else {
      assert.ok(!raw && ["ReferenceError", "TypeError", "RangeError", "Test262Error"].includes(row.type));
    }
    return;
  }
  if (profile === "moduleErrors") {
    assert.ok(row.flags.includes("module") &&
      row.flags.every(f => ["module", "generated"].includes(f)), row.path);
    assert.deepEqual(row.harness, ["assert.js", "sta.js"], row.path);
    assert.deepEqual(row.includes, [], row.path);
    assert.deepEqual(row.modes, ["module"], row.path);
    assert.equal(row.type, "SyntaxError");
    return;
  }
  if (["async", "asyncGen", "asyncClose"].includes(profile)) {
    assert.ok(row.flags.includes("async") &&
      row.flags.every(f => ["onlyStrict", "noStrict", "generated", "async"].includes(f)), row.path);
    assert.deepEqual(row.harness, ["assert.js", "sta.js", "doneprintHandle.js"], row.path);
    assert.deepEqual(row.includes, [], row.path);
    assert.deepEqual(row.modes, modes(row.flags), row.path);
    assert.equal(row.type, null);
    return;
  }
  if (profile === "runtime") {
    assert.ok(Object.hasOwn(errors, row.type), row.path);
    assert.ok(row.flags.every(f => ["onlyStrict", "noStrict", "generated", "raw"].includes(f)), row.path);
    const raw = row.flags.includes("raw");
    assert.deepEqual(row.harness, raw ? [] : ["assert.js", "sta.js"], row.path);
    assert.deepEqual(row.includes, [], row.path);
    assert.deepEqual(row.modes, modes(row.flags), row.path);
    assert.ok(!raw || row.type !== "Test262Error", row.path);
    return;
  }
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

// Compile the fixed term elaborators once in this worker's fresh private
// directory. No case data, equalities or per-source proofs enter this file.
function compilePrelude({ dir, lean, src }) {
  writeFileSync(join(dir, "ReplayBasis.lean"), src("test262/Prelude.lean"));
  const output = lean("replayBasis", ["-o", "ReplayBasis.olean", "ReplayBasis.lean"], "", dir);
  assert.equal(output, "", "unexpected output when preparing the proof templates");
  return src("test262/Replay.lean");
}

// Only numeric indices and fixed, locally versioned templates enter Lean code.
// Each theorem checks bytes from separate data files, including the comments.
function batch({ dir, lean, src }, cases, offset, prelude) {
  const statements = [prelude];
  const audits = [];
  for (const [i, { row, source, profile, dependencies }] of cases.entries()) {
    const id = "Case" + (offset + i);
    writeFileSync(join(dir, id + ".raw"), source);
    if (profile === "resolution" || profile === "moduleRuntime") {
      const files = graphSources({ row, source, dependencies }).map(([name, text], j) => {
        const stem = id + "." + j;
        writeFileSync(join(dir, stem + ".name"), name);
        if (j) writeFileSync(join(dir, stem + ".raw"), text);
        return '⟨include_str "' + stem + '.name", include_str "' + (j ? stem : id) + '.raw"⟩';
      });
      const expected = profile === "resolution" ? ".resolution" : "(.runtime ." + errors[row.type] + ")";
      statements.push(src("test262/Module.lean").replaceAll("Case0", id)
        .replace("EXPECTED", expected).replace("GRAPH", files.join(",\n  ")));
      audits.push([id + ".module"]);
    } else if (profile === "moduleErrors") {
      statements.push(src("test262/ModuleErrors.lean").replaceAll("Case0", id));
      audits.push([id + ".module"]);
    } else if (row.phase === "positive") {
      const [header, body] = split(source);
      writeFileSync(join(dir, id + ".header"), header);
      writeFileSync(join(dir, id + ".body"), body);
      statements.push(src("test262/" + profiles[profile].template + ".lean").replaceAll("Case0", id));
      audits.push([id + ".proved"]);
    } else if (row.phase === "runtime") {
      assert.ok(Object.hasOwn(errors, row.type));
      const template = src("test262/Runtime.lean").split("\n").filter(line =>
        !["sloppy", "strict", "raw"].some(m => !row.modes.includes(m) &&
          (line.startsWith("theorem " + m + " ") || line === "#print axioms Case0." + m)));
      statements.push(template.join("\n").replaceAll("Case0", id).replaceAll("EXPECTED", errors[row.type]));
      audits.push(row.modes.map(m => id + "." + m));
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
  const rows = cases.map(({ row, source, profile, dependencies }, index) => {
    const gates = audits[index];
    assert.equal(gates.length, row.phase === "positive" ? 1 : row.modes.length, row.path);
    const audit = Object.fromEntries(gates.map(k => [k, axiomList(k, output[cursor++])]));
    const line = output[cursor++];
    assert.ok(line?.startsWith("source "), row.path);
    const expected = dependencies ? graphSources({ row, source, dependencies }) : source;
    assert.deepEqual(JSON.parse(line.slice(7)), expected, "Lean source mismatch for " + row.path);
    const proof = { path: row.path, sha256: row.sha256, profile, modes: row.modes, audit };
    if (dependencies) proof.dependencies = dependencyReceipts(dependencies);
    return proof;
  });
  assert.equal(cursor, output.length, "unexpected Lean output");
  return rows;
}

// The observation phase only runs on reviewed, pinned sources that have
// already passed the proof checks. A VM context is not a security sandbox.
function realm(row, harness) {
  const ctx = createContext();
  for (const name of row.harness) {
    new Script(harness.get(name), { filename: "harness/" + name })
      .runInContext(ctx, { timeout: 1000 });
  }
  return ctx;
}

export function observe({ row, source }, harness) {
  assert.ok(!row.flags.includes("async") && !row.flags.includes("module"), row.path);
  for (const mode of row.modes) {
    const ctx = realm(row, harness);
    const filename = row.path;
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    if (row.phase === "parse") {
      // A runtime exception can never count as a parse error.
      assert.throws(() => new Script(text, { filename }), SyntaxError, filename);
    } else {
      const script = new Script(text, { filename });
      if (row.phase === "runtime") {
        assert.ok(Object.hasOwn(errors, row.type), filename);
        // Resolve before evaluation, in the same realm as the Script.
        // Compilation above is deliberately outside the exception check.
        const expected = new Script(row.type).runInContext(ctx, { timeout: 1000 });
        assert.equal(typeof expected, "function", filename);
        assert.throws(() => script.runInContext(ctx, { timeout: 1000 }),
          error => error?.constructor === expected && error instanceof expected, filename);
      } else {
        assert.equal(row.phase, "positive");
        script.runInContext(ctx, { timeout: 1000 });
      }
    }
  }
  return row.modes.length;
}

// The entire discrepancy list is pinned. Cases still require proofs
// and a reproducible, specifically identified engine outcome.
export function disagreements(inventory, cases, manifest) {
  const { revision, node, groups } = manifest;
  assert.deepEqual([revision, node], [pin.revision, process.version]);
  const seen = new Set(cases.map(c => c.row.path));
  return groups.flatMap(({ profile, phase, expected, observed, files }) => {
    const supported = {
      imports: ["parse", "SyntaxError", "accepted"],
      iterations: ["parse", "SyntaxError", "accepted"],
      runtime: ["runtime", "ReferenceError", "normal"],
      resolution: ["resolution", "SyntaxError", "parse SyntaxError"],
    };
    assert.ok(Object.hasOwn(supported, profile));
    assert.deepEqual([phase, expected, observed], supported[profile]);
    assert.deepEqual(files, files.toSorted());
    return files.map(path => {
      assert.ok(!seen.has(path), "duplicate or credited divergence " + path);
      seen.add(path);
      const row = inventory.files.get(path);
      route(row, profile);
      assert.equal(row.type, expected);
      return { row, profile, source: inventory.read(row) };
    });
  });
}

export function observeDisagreement({ row, source, profile, dependencies }, harness) {
  route(row, profile);
  if (profile === "resolution") {
    assert.equal(row.path, "test/language/import/import-defer/errors/syntax-error/import-defer-of-syntax-error-fails.js");
    return observeModules([{ row: { ...row, phase: "parse" }, source, dependencies }], harness);
  }
  if (profile === "runtime") {
    assert.equal(row.type, "ReferenceError");
    assert.deepEqual(row.modes, ["strict"]);
    const ctx = realm(row, harness);
    assert.equal(new Script('"undeclared" in this').runInContext(ctx), false);
    const result = new Script('"use strict";\n' + source, { filename: row.path })
      .runInContext(ctx, { timeout: 1000 });
    assert.equal(result, 5, row.path);
    assert.equal(ctx.undeclared, 5, row.path);
    return 1;
  }
  assert.ok(profile === "imports" || profile === "iterations");
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    // Parse only. In particular, never follow an import in a negative test.
    assert.doesNotThrow(() => new Script(text, { filename: row.path }),
      "unexpected engine change for " + row.path + " in " + mode);
  }
  return row.modes.length;
}

export function prepare(inventory, targets, manifest, workers = 1) {
  const cases = inputs(inventory, targets);
  const separate = disagreements(inventory, cases, manifest);
  const graphs = [...cases, ...separate].filter(c => c.profile === "resolution" || c.profile === "moduleRuntime");
  assert.deepEqual(Object.keys(graphInputs), graphs.map(c => c.row.path).sort(), "incomplete graph list");
  for (const c of graphs) c.dependencies = dependenciesFor(inventory, c.row, graphInputs[c.row.path]);
  return { inventory, cases, separate, schedule: plan(cases, separate, workers),
    environment: environment(modules, checks) };
}

export function prove(work, worker = 0, onProgress = () => {}) {
  const start = performance.now();
  const assigned = assignment(work.schedule, worker).map(task =>
    ({ ...task, lane: task.difference ? "differences" : "review" }));
  const progress = meter(assigned, onProgress);
  const result = check({ modules, checks, onReady: progress.preparing, measure: true }, tools => {
    const prelude = compilePrelude(tools);
    if (assigned.length) progress.stage("Replaying " + assigned[0].profile);
    const batches = [];
    for (const [i, task] of assigned.entries()) {
      try {
        const proofs = batch(tools, task.cases, task.offset, prelude);
        batches.push({ offset: task.offset, proofs });
      } catch (error) {
        console.error("Failed proof batch", task.profile, task.cases.map(c => c.row.path));
        throw error;
      }
      progress.checked(task);
      if (assigned[i+1]?.profile !== task.profile || assigned[i+1]?.lane !== task.lane) {
        console.error("Checked", task.lane === "review" ? task.profile : task.lane,
          "through batch", i+1, "of", assigned.length);
      }
    }
    const objectChecks = compareObjects(tools.run, work.inventory.dir);
    return { batches, objectChecks };
  });
  for (const b of result.batches) b.replayMs = result.timingsMs["batch-" + b.offset];
  const part = { worker, workers: work.schedule.workers, environment: work.environment, ...result,
    totalMs: Math.round(performance.now() - start) };
  validate(work.schedule, work.environment, part, worker);
  return part;
}

export function verify(work, parts) {
  const result = collect(work.schedule, work.environment, parts);
  const start = performance.now();
  const proxyChecks = compareProxies();
  const assignmentChecks = compareAssignments(work.inventory.harness);
  const pending = work.cases.filter(c => c.row.flags.includes("async"));
  const asyncObservations = observeAsync(pending, work.inventory.harness);
  const modules = work.cases.filter(c => c.row.flags.includes("module"));
  const moduleObservations = observeModules(modules, work.inventory.harness);
  let observations = asyncObservations + moduleObservations;
  for (const c of work.cases) {
    if (!c.row.flags.some(f => f === "module" || f === "async")) observations += observe(c, work.inventory.harness);
  }
  for (const c of work.separate) result.differences.observations += observeDisagreement(c, work.inventory.harness);
  return { ...result, observations, asyncObservations, moduleObservations, assignmentChecks, proxyChecks, engineMs: Math.round(performance.now() - start) };
}

export function suggest(inventory) {
  const candidates = [];
  for (const row of inventory.files.values()) {
    if (Object.hasOwn(graphInputs, row.path)) {
      const profile = row.phase === "resolution" ? "resolution" : "moduleRuntime";
      route(row, profile);
      const dependencies = dependenciesFor(inventory, row, graphInputs[row.path]);
      const graph = graphSources({ row, source: inventory.read(row), dependencies });
      candidates.push(JSON.stringify([row.path, profile, row.type, JSON.stringify(graph)]));
      continue;
    }
    if (row.phase === "parse" && row.type === "SyntaxError" && row.flags.includes("module") &&
        !row.includes.length && row.flags.every(f => ["module", "generated"].includes(f))) {
      candidates.push(JSON.stringify([row.path, "moduleErrors", "", inventory.read(row)]));
      continue;
    }
    if (row.phase === "positive" && row.flags.includes("async") && !row.includes.length &&
        row.flags.every(f => ["onlyStrict", "noStrict", "generated", "async"].includes(f))) {
      const [header, body] = split(inventory.read(row));
      candidates.push(JSON.stringify([row.path, "async", header, body]));
      continue;
    }
    if (row.phase === "runtime" && Object.hasOwn(errors, row.type) && !row.includes.length &&
        row.flags.every(f => ["onlyStrict", "noStrict", "generated", "raw"].includes(f))) {
      const spec = [row.type, ...row.modes].join("/");
      candidates.push(JSON.stringify([row.path, "runtime", spec, inventory.read(row)]));
      continue;
    }
    if (!row.flags.every(f => ["onlyStrict", "noStrict", "generated"].includes(f))) continue;
    if (!["parse", "positive"].includes(row.phase)) continue;
    const negative = row.phase === "parse";
    if (negative && row.type !== "SyntaxError") continue;
    if (negative && row.includes.length) continue;
    let kind = negative ? row.modes[0] : Object.keys(profiles).find(name => {
      const { phase, includes = [] } = profiles[name];
      return phase === "positive" && includes.length === row.includes.length &&
        includes.every((x, i) => x === row.includes[i]);
    });
    if (!kind) continue;
    const [header, body] = split(inventory.read(row));
    if (kind === "positive" && /^\s*assert\.throws\b/.test(body) && /\bnew\s+\w+\./.test(body)) {
      kind = "directConstructors";
    }
    if (kind === "positive" && /\bObject\s*\.\s*assign\b/.test(body)) kind = "assign";
    if (kind === "assignCompare" && !/\bObject\s*\.\s*assign\b/.test(body)) continue;
    if (kind === "positive" && !/\bclass\b/.test(body) && (/\bArray\b/.test(body) ||
        (/^\s*(?:var|try|assert|Function)\b/.test(body) && body.includes("[")))) kind = "arrayScript";
    if (kind === "positive" && !/^\s*assert\b/.test(body)) {
      if (!/\bclass\b/.test(body)) continue;
      kind = "classes";
    }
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
