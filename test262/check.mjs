import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createContext, Script } from "node:vm";
import { modes, noDiagnostic, pin } from "./inventory.mjs";
import { auditShare } from "./audits.mjs";
import { assignment, collect, dependencyReceipts, environment, plan, validate } from "./parts.mjs";
import { meter } from "./replay-graph.mjs";
import { compareAssignments } from "./assignment-controls.mjs";
import { dependenciesFor, graphSources, observeModules } from "./modules.mjs";
import { compareRealmNames } from "./realm.mjs";
import { observeAsync } from "./jobs.mjs";
import { compareProxies } from "../tests/proxy-controls.mjs";
import { compareObjects } from "../tests/compare-objects.mjs";
import { axiomList, check } from "../tests/lean.mjs";

const graphInputs = JSON.parse(readFileSync(new URL("module-inputs.json", import.meta.url)));
const modules = [
  "Test262Reflexivity", "Syntax", "Test262RealmNames", "TextValue", "ValueLogic", "ValueInput", "ValueSource",
  "NumberValue", "NumberPrecision", "NumberOrder", "ValueDomain",
  "Test262DecimalGrid", "Test262DecimalRound", "Test262Decimal", "Test262Lex", "Test262LexFacts",
  "Test262Source", "Test262Syntax", "Test262Assert", "Test262Number", "Test262Positive",
  "TestNegativeGrammar", "TestNegativeLex", "TestNegative", "TestNegativeControls", "TestNegativeStrict",
  "TestNegativeTargetsLex", "TestNegativeTargetsGrammar", "TestNegativeTargetsRead",
  "TestNegativeTargets", "TestNegativeTargetsStrict", "TestNegativeNames",
  "Test262Identifier", "TestNegativeNumerics",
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
  "TestNegativeControlLex", "TestNegativeControlGrammar", "TestNegativeControlFlow", "TestNegativeControlShape", "TestNegativeControlScope", "TestNegativeControlBasics", "TestNegativeControl",
  "TestNegativeRawGrammar", "TestNegativeRawRead", "TestNegativeRaw",
  "TestNegativeLexicalGrammar", "TestNegativeLexicalCode", "TestNegativeLexicalContext", "TestNegativeLexical",
  "TestNegativeResourceGrammar", "TestNegativeResourceRead", "TestNegativeResources",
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
  "Test262AsyncTrace", "Test262PromiseFrame", "Test262AsyncDelta", "Test262AsyncEffects",
  "Test262AsyncPost", "Test262AsyncGenDelta", "Test262AsyncGenSegments", "Test262AsyncGenEffects",
  "Test262AsyncGenPost", "Test262AsyncGenObserve",
  "Test262BindingSyntax", "Test262BindingState", "Test262BindingEffects", "Test262BindingIterator",
  "Test262BindingPattern", "Test262BindingScript", "Test262BindingLex", "Test262BindingExpressions",
  "Test262BindingRead", "Test262BindingSetup", "Test262BindingTests", "Test262BindingDirect",
  "Test262BindingParameters", "Test262BindingCorrect", "Test262BindingLaws",
  "Test262WriteSyntax", "Test262WriteLex", "Test262WriteOrder", "Test262WritePattern",
  "Test262WriteObserve", "Test262WriteExec", "Test262WriteRead", "Test262WriteParse",
  "Test262WriteCorrect",
  "Test262PromiseMethodSyntax", "Test262PromiseMethodResolution", "Test262PromiseMethodExec",
  "Test262PromiseMethodLex", "Test262PromiseMethodCallbacks", "Test262PromiseMethodRead",
  "Test262PromiseMethodDelta", "Test262PromiseMethodCalls", "Test262PromiseMethodOnce",
  "Test262PromiseMethodJobs", "Test262PromiseMethodLaunch", "Test262PromiseMethodPost",
  "Test262PromiseMethodCorrect", "Test262PromiseMethod",
  "Test262AsyncForBindingRead", "Test262AsyncForBindingModel", "Test262AsyncForBindingExec",
  "Test262AsyncForBindingDelta", "Test262AsyncForBindingOrder", "Test262AsyncForBindingFrame",
  "Test262AsyncForBindingInput", "Test262AsyncForBindingObserver", "Test262AsyncForBindingCorrect",
  "Test262AsyncForBinding",
  "Test262AsyncBindingRead", "Test262AsyncBindingExec", "Test262AsyncBindingJobs",
  "Test262AsyncBindingCorrect", "Test262AsyncBindingEffects", "Test262AsyncBinding",
  "ObjectIsArray", "ObjectIsArrayPath", "Test262IsArrayRead", "Test262IsArrayRealm",
  "Test262IsArray",
  "IteratorSpread", "IteratorSpreadTrace", "Test262SpreadSyntax", "Test262SpreadInputs",
  "Test262SpreadRead", "Test262SpreadOps", "Test262SpreadOrder", "Test262SpreadExec",
  "Test262SpreadLaws", "Test262Spread",
  "ObjectCopyData", "ObjectCopyOrder", "Test262CopyHelper", "Test262CopySyntax", "Test262CopyInputs",
  "Test262CopyObservations", "Test262CopyRead", "Test262CopyRealm", "Test262CopyLiteral",
  "Test262CopyExec", "Test262CopyOrder", "Test262CopyAssertions", "Test262Copy",
  "SuperCall", "SuperCallClosed", "Test262SuperRead", "Test262SuperBridge", "Test262Super",
  "Test262ComputedSyntax", "Test262ComputedFunction", "Test262ComputedRadix",
  "Test262ComputedLex", "Test262ComputedRead", "Test262ComputedParse",
  "Test262ComputedExpression", "Test262ComputedProperty", "Test262ComputedInstall",
  "Test262ComputedObserve", "Test262Computed",
  "ObjectArrayLiteral", "ObjectArrayLiteralFrame", "Test262LiteralLex", "Test262LiteralRead",
  "Test262LiteralExec", "Test262LiteralLaws", "Test262Literal",
  "ObjectArraySearchWindow", "ObjectArraySearchProbe", "ObjectArraySearchScan",
  "ObjectArraySearchMatch", "ObjectArraySearch", "Test262ArraySearchSyntax",
  "Test262ArraySearchTerm", "Test262ArraySearchInputs", "Test262ArraySearchRead",
  "Test262ArraySearchRealm", "Test262ArraySearchConversion", "Test262ArraySearchExec",
  "Test262ArraySearchLaws", "Test262ArraySearch",
  "Test262ClassElementsSyntax", "Test262ClassElementsLex", "Test262ClassElementsRead",
  "Test262ClassElementsParse", "Test262ClassElementsKeys", "Test262ClassElementsCalls",
  "Test262ClassElementsRuntime", "Test262ClassElements",
  "ObjectToPrimitive", "ObjectToPrimitiveLaws", "ObjectArrayDefine", "Test262SearchEffectsSyntax",
  "Test262SearchEffectsBodies", "Test262SearchEffectsDefine", "Test262SearchEffectsInputs",
  "Test262SearchEffectsRead", "Test262SearchEffectsRealm", "Test262SearchEffectsHeap",
  "Test262SearchEffectsActions", "Test262SearchEffectsOps", "Test262SearchEffectsExec",
  "Test262SearchEffectsTrace", "Test262SearchEffectsLaws", "Test262SearchEffects",
];
const checks = [
  "ObjectToPrimitiveAudit", "ObjectArrayDefineAudit", "Test262SearchEffectsAudit",
  "Test262SearchEffectsControls", "Test262SearchEffectsBoundary",
  "Test262ClassElementsTests",
  "ObjectArraySearchAudit", "Test262ArraySearchAudit", "Test262ArraySearchControls",
  "Test262ArraySearchBoundary",
  "ObjectArrayLiteralAudit", "Test262LiteralAudit", "Test262LiteralControls",
  "Test262LiteralBoundary",
  "Test262IdentifierTests", "Test262ComputedTests",
  "SuperCallAudit", "SuperCallTests", "Test262SuperAudit", "Test262SuperControls",
  "Test262SuperBoundary",
  "ObjectCopyAudit", "Test262CopyAudit", "Test262CopyControls", "Test262CopyBoundary",

  "IteratorSpreadAudit", "Test262SpreadAudit", "Test262SpreadControls", "Test262SpreadBoundary",
  "Test262RealmNamesTests", "Test262BindingAudit", "Test262BindingControls",
  "Test262WriteAudit", "Test262WriteControls",
  "Test262BindingClosures", "Test262AsyncPostTests",
  "ObjectIsArrayAudit", "Test262IsArrayAudit", "Test262IsArrayControls", "Test262IsArrayBoundary",
  "Test262PromiseMethodTests",
  "Test262AsyncForBindingTests", "Test262AsyncCloseTests", "Test262AsyncBindingTests",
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
  "TestNegativeControlTests", "TestNegativeRawTests",
  "TestNegativeLexicalTests",
  "TestNegativeResourcesTests",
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
  write: { phase: "positive", template: "Write" },
  writeProperties: { phase: "positive", template: "Write", includes: ["propertyHelper.js"] },
  writeCompareProperties: {
    phase: "positive", template: "Write", includes: ["compareArray.js", "propertyHelper.js"],
  },
  binding: { phase: "positive", template: "Binding" },
  bindingCompare: { phase: "positive", template: "Binding", includes: ["compareArray.js"] },
  bindingProperties: { phase: "positive", template: "Binding", includes: ["propertyHelper.js"] },
  spread: { phase: "positive", template: "Spread" },
  copy: { phase: "positive", template: "Copy" },
  copyProperty: { phase: "positive", template: "CopyProperty", includes: ["propertyHelper.js"] },
  copyCompare: { phase: "positive", template: "CopyCompare", includes: ["compareArray.js"] },
  superItems: { phase: "positive", template: "SuperItems" },
  superCopy: { phase: "positive", template: "SuperCopy" },
  superProperty: { phase: "positive", template: "SuperProperty", includes: ["propertyHelper.js"] },
  superCompare: { phase: "positive", template: "SuperCompare", includes: ["compareArray.js"] },
  classComputed: { phase: "positive", template: "ClassComputed" },
  arrayLiteral: { phase: "positive", template: "Literal" },
  arraySearch: { phase: "positive", template: "ArraySearch" },
  classElements: { phase: "positive", template: "ClassElements", includes: ["compareArray.js"] },
  searchEffects: { phase: "positive", template: "SearchEffects" },
  assignArray: { phase: "positive", template: "AssignArray" },
  assignProxy: { phase: "positive", template: "AssignProxy" },
  assignProxyCompare: { phase: "positive", template: "AssignProxyCompare", includes: ["compareArray.js"] },
  async: { phase: "positive", template: "Async" },
  asyncGen: { phase: "positive", template: "AsyncGen" },
  asyncForBinding: { phase: "positive", template: "AsyncForBinding" },
  asyncForBindingProperties: {
    phase: "positive", template: "AsyncForBinding", includes: ["propertyHelper.js"],
  },
  asyncPromiseMethod: { phase: "positive", template: "PromiseMethod" },
  asyncPromiseSequence: {
    phase: "positive", template: "PromiseMethod", includes: ["promiseHelper.js"],
  },
  asyncBinding: { phase: "positive", template: "AsyncBinding" },
  asyncBindingCompare: { phase: "positive", template: "AsyncBinding", includes: ["compareArray.js"] },
  asyncBindingProperties: { phase: "positive", template: "AsyncBinding", includes: ["propertyHelper.js"] },
  runtime: { phase: "runtime" },
  blocks: { phase: "parse", namespace: "Negative.BlockErrors" },
  unicodeSets: { phase: "parse", namespace: "Negative.UnicodeSets" },
  iterations: { phase: "parse", namespace: "Negative.IterationErrors" },
  functions: { phase: "parse", namespace: "Negative.FunctionErrors" },
  control: { phase: "parse", namespace: "Negative.ControlErrors" },
  lexicalErrors: { phase: "parse", namespace: "Negative.LexicalErrors" },
  resourceErrors: { phase: "parse", namespace: "Negative.ResourceErrors" },
  scopes: { phase: "parse", namespace: "Negative.Scopes" },
  resolution: { phase: "resolution", template: "Module" },
  moduleRuntime: { phase: "runtime", template: "Module" },
  rawErrors: { phase: "parse", template: "RawErrors" },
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

function patternModes(row) {
  assert.deepEqual(row.modes, modes(row.flags), row.path);
  return row.modes.length === 2 ? "both" : row.modes[0];
}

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
  if (profile === "rawErrors") {
    assert.deepEqual(row.flags, ["raw"], row.path);
    assert.deepEqual(row.harness, [], row.path);
    assert.deepEqual(row.includes, [], row.path);
    assert.deepEqual(row.modes, ["raw"], row.path);
    assert.equal(row.type, "SyntaxError");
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
  if (["Async", "AsyncGen", "AsyncClose", "AsyncBinding", "AsyncForBinding", "PromiseMethod"]
    .includes(profiles[profile].template)) {
    assert.ok(row.flags.includes("async") &&
      row.flags.every(f => ["onlyStrict", "noStrict", "generated", "async"].includes(f)), row.path);
    const extra = profiles[profile].includes ?? [];
    assert.deepEqual(row.harness, ["assert.js", "sta.js", "doneprintHandle.js", ...extra], row.path);
    assert.deepEqual(row.includes, extra, row.path);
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
  assert.deepEqual(row.modes, modes(row.flags), row.path);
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
      assert.ok(!noDiagnostic.includes(path), "missing engine result for " + path);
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
    } else if (profile === "moduleErrors" || profile === "rawErrors") {
      statements.push(src("test262/" + profiles[profile].template + ".lean").replaceAll("Case0", id));
      audits.push([id + "." + row.modes[0]]);
    } else if (row.phase === "positive") {
      const [header, body] = split(source);
      writeFileSync(join(dir, id + ".header"), header);
      writeFileSync(join(dir, id + ".body"), body);
      const code = src("test262/" + profiles[profile].template + ".lean");
      statements.push(code.replaceAll("Case0", id)
        .replaceAll("REQUIRED", patternModes(row))
        .replaceAll("PROMISE_HELPER", String(row.includes.includes("promiseHelper.js")))
        .replaceAll("HELPERS", String(row.includes.includes("propertyHelper.js"))));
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
  assert.ok(!noDiagnostic.includes(row.path), row.path);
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

const escapedFieldPaths = /^test\/language\/(expressions|statements)\/class\/elements\/escaped-(get|set)-field-asi-before-(comment|computed-field|field|method|private-field)\.js$/;
const escapedFieldError = "Keyword must not contain escaped characters";

// The entire discrepancy list is pinned. Cases still require proofs
// and a reproducible, specifically identified engine outcome.
export function disagreements(inventory, cases, manifest) {
  const { revision, node, groups } = manifest;
  assert.deepEqual([revision, node], [pin.revision, process.version]);
  const seen = new Set(cases.map(c => c.row.path));
  return groups.flatMap(({ profile, phase, expected, observed, message, files }) => {
    const supported = {
      imports: ["parse", "SyntaxError", "accepted"],
      iterations: ["parse", "SyntaxError", "accepted"],
      resourceErrors: ["parse", "SyntaxError", "accepted"],
      runtime: ["runtime", "ReferenceError", "normal"],
      resolution: ["resolution", "SyntaxError", "parse SyntaxError"],
      classElements: ["positive", null, "parse SyntaxError"],
    };
    assert.ok(Object.hasOwn(supported, profile));
    assert.deepEqual([phase, expected, observed], supported[profile]);
    if (profile === "classElements") {
      assert.equal(message, escapedFieldError);
      assert.equal(files.length, 20);
      for (const path of files) assert.match(path, escapedFieldPaths);
    } else assert.equal(message, undefined);
    assert.deepEqual(files, files.toSorted());
    return files.map(path => {
      assert.ok(!noDiagnostic.includes(path), path);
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
  assert.ok(!noDiagnostic.includes(row.path), row.path);
  if (profile === "classElements") {
    assert.match(row.path, escapedFieldPaths);
    assert.deepEqual(row.modes, ["sloppy", "strict"]);
    for (const mode of row.modes) {
      const text = (mode === "strict" ? '"use strict";\n' : "") + source;
      assert.throws(() => new Script(text, { filename: row.path }),
        e => e?.constructor === SyntaxError && e.name === "SyntaxError" && e.message === escapedFieldError,
        "unexpected engine change for " + row.path + " in " + mode);
    }
    return row.modes.length;
  }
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
  assert.ok(["imports", "iterations", "resourceErrors"].includes(profile));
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
  assert.deepEqual(manifest.noDiagnostic, noDiagnostic);
  const kernelOnly = noDiagnostic.map(path => {
    const row = inventory.files.get(path);
    route(row, "resourceErrors");
    assert.deepEqual(row.modes, ["sloppy", "strict"]);
    return { row, profile: "resourceErrors", source: inventory.read(row) };
  });
  const graphs = [...cases, ...separate].filter(c => c.profile === "resolution" || c.profile === "moduleRuntime");
  assert.deepEqual(Object.keys(graphInputs), graphs.map(c => c.row.path).sort(), "incomplete graph list");
  for (const c of graphs) c.dependencies = dependenciesFor(inventory, c.row, graphInputs[c.row.path]);
  return { inventory, cases, separate, kernelOnly, schedule: plan(cases, separate, workers, kernelOnly),
    environment: environment(modules, checks) };
}

export function prove(work, worker = 0, onProgress = () => {}) {
  const start = performance.now();
  const assigned = assignment(work.schedule, worker);
  const progress = meter(assigned, onProgress);
  const share = auditShare(work.environment, worker, work.schedule.workers);
  const result = check({ modules, checks: share.checks, onReady: progress.preparing, measure: true }, tools => {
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
    const realmNames = tools.run("RealmInventory", []);
    return { batches, objectChecks, realmNames };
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
  const globals = compareRealmNames(work.inventory.harness, result.realmNames);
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
  return { ...result, globals, observations, asyncObservations, moduleObservations, assignmentChecks, proxyChecks, engineMs: Math.round(performance.now() - start) };
}

export function suggest(inventory) {
  const candidates = [];
  for (const row of inventory.files.values()) {
    if (noDiagnostic.includes(row.path)) continue;
    if (Object.hasOwn(graphInputs, row.path)) {
      const profile = row.phase === "resolution" ? "resolution" : "moduleRuntime";
      route(row, profile);
      const dependencies = dependenciesFor(inventory, row, graphInputs[row.path]);
      const graph = graphSources({ row, source: inventory.read(row), dependencies });
      candidates.push(JSON.stringify([row.path, profile, row.type, JSON.stringify(graph)]));
      continue;
    }
    if (row.phase === "parse" && row.type === "SyntaxError" && !row.includes.length &&
        row.flags.length === 1 && row.flags[0] === "raw") {
      candidates.push(JSON.stringify([row.path, "rawErrors", "", inventory.read(row)]));
      continue;
    }
    if (row.phase === "parse" && row.type === "SyntaxError" && row.flags.includes("module") &&
        !row.includes.length && row.flags.every(f => ["module", "generated"].includes(f))) {
      candidates.push(JSON.stringify([row.path, "moduleErrors", "", inventory.read(row)]));
      continue;
    }
    if (row.phase === "positive" && row.flags.includes("async") && row.includes.length <= 1 &&
        row.flags.every(f => ["onlyStrict", "noStrict", "generated", "async"].includes(f))) {
      const [header, body] = split(inventory.read(row));
      const kind = row.includes.length === 0 ? "async"
        : row.includes[0] === "compareArray.js" ? "asyncBindingCompare"
        : row.includes[0] === "propertyHelper.js" ? "asyncBindingProperties"
        : row.includes[0] === "promiseHelper.js" ? "asyncPromiseSequence" : null;
      if (kind) candidates.push(JSON.stringify([row.path, kind, header, body]));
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
    if (!negative && /\bsuper\s*\(/.test(body) && body.includes("...")) {
      if (kind === "positive") kind = "superItems";
      else if (kind === "assignCompare") kind = "superCompare";
      else if (kind === "properties") kind = "superProperty";
    }
    if (kind === "positive" && row.features.includes("computed-property-names")) kind = "classComputed";
    if (!negative && row.features.includes("object-spread")) {
      if (kind === "positive") kind = "copy";
      else if (kind === "assignCompare") kind = "copyCompare";
      else if (kind === "properties") kind = "copyProperty";
    }
    if (!negative && row.features.some(f => ["destructuring-binding", "destructuring-assignment"].includes(f))) {
      if (kind === "positive") kind = "binding";
      else if (kind === "assignCompare") kind = "bindingCompare";
      else if (kind === "properties") kind = "bindingProperties";
      if (["binding", "bindingProperties", "writeCompareProperties"].includes(kind)) {
        kind += "/" + patternModes(row);
      }
    }
    if (kind === "positive" && /^\s*assert\.throws\b/.test(body) && /\bnew\s+\w+\./.test(body)) {
      kind = "directConstructors";
    }
    if (kind === "positive" && /\bObject\s*\.\s*assign\b/.test(body)) kind = "assign";
    if (kind === "assignCompare" && row.features.includes("class-fields-public")) kind = "classElements";
    if (kind === "assignCompare" && !/\bObject\s*\.\s*assign\b/.test(body)) continue;
    if (kind === "positive" && body.includes("...") && !/\bclass\b/.test(body)) kind = "spread";
    if (kind === "positive" && !/\bclass\b/.test(body) && (/\b(?:Array|includes|indexOf|lastIndexOf)\b/.test(body) ||
        (/^\s*(?:var|try|assert|Function)\b/.test(body) && body.includes("[")))) kind = "arrayScript";
    if (kind === "positive" && !/^\s*assert\b/.test(body)) {
      if (/\bclass\b/.test(body)) kind = "classes";
      else if (/\bvar\b/.test(body) && body.includes("{")) kind = "classComputed";
      else continue;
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
