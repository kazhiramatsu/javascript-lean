// Run module observations under the pinned Node VM flag in a child.
// A parse-negative case never reaches linking. The loader accepts only
// explicitly supplied same-directory sources, with no filesystem fallback.
import assert from "node:assert/strict";
import { forOfUsingDraftMetadata, monitorForOfUsing } from "./for-of-using-draft.mjs";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { setImmediate } from "node:timers/promises";
import { basename, dirname, isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import vm from "node:vm";
import { checkOptions, optionCases, loadOptions, optionAssertions, optionScripts, optionFixture } from "./import-options.mjs";
import { completionMonitor } from "./jobs.mjs";
import { orderMonitor, validateOrder } from "./module-order.mjs";
import { metaProfile, validateMeta, metaResults, metaAssertions } from "./import-meta.mjs";
import { cycleProfile, validateCycle } from "./import-cycle.mjs";
import { streamAssertions, streamProfiles, streamResults, validateStream } from "./import-streams.mjs";
import { isOnce, onceAssertions, validateOnce } from "./import-once.mjs";
import { isReuse, reuseAssertions, validateReuse } from "./import-reuse.mjs";
import { activeTests, checkActive } from "./dynamic-script.mjs";
import { nativeScript, observeNativeScript, validateNativeScript } from "./source-script.mjs";
import { deferredCall, validateDeferredCall } from "./deferred-call.mjs";
import { importValue, importValueMetadata, importValueResults } from "./module-import-values.mjs";
import { clientMetadata, isClient, validateClient, clientAssertions, clientResults } from "./module-clients.mjs";
import { shadowMetadata, observeShadow } from "./module-shadow.mjs";
import { objectAssertions, objectMetadata, objectResults } from "./module-object.mjs";
import { resourceMetadata, resourceAssertions, resourceResults, exportedResource, verifyExportFailure } from "./module-resource.mjs";
import { cacheMetadata, beforeImport, cacheResults, dfsResults, overlapAssertions, overlapResults } from "./module-cache.mjs";
import { schedule, scheduleResults } from "./module-schedule.mjs";
import { payload, payloadInputs, observePayload } from "./module-payload.mjs";
import { deferredOrder, observeOrder, orderMetadata } from "./deferred-order.mjs";
import { deferred, observeDeferred, validateDeferred } from "./deferred-native.mjs";
import { observeSourceGraph, validateExport } from "./source-native.mjs";
import { installSourceRealm, sourceRealm, validateSourceRealm } from "./module-source-realm.mjs";
import { scriptContext } from "./realm.mjs";
import counts from "./module-observations.json" with { type: "json" };

export const assertionCounts = Object.freeze(counts);
export const argumentScripts = Object.freeze(["asyncDynamicArgument", "asyncDynamicArgumentSloppy"]);
export const argumentScript = row => row.flags.includes("noStrict") ? "asyncDynamicArgumentSloppy" : "asyncDynamicArgument";

export function validateSourceReject(row) {
  assert.equal(row.phase, "positive", row.path);
  assert.equal(row.type, null, row.path);
  assert.deepEqual(row.modes, ["sloppy", "strict"], row.path);
  assert.deepEqual(row.flags, ["generated", "async"], row.path);
  assert.deepEqual(row.includes, [], row.path);
  assert.deepEqual(row.harness, ["assert.js", "sta.js", "doneprintHandle.js"], row.path);
  const features = ["source-phase-imports", "dynamic-import"];
  if (row.features.includes("async-iteration")) features.push("async-iteration");
  assert.deepEqual(row.features, features, row.path);
}

export function validateArgument(row, profile) {
  assert.equal(profile, argumentScript(row), row.path);
  assert.equal(row.phase, "positive", row.path);
  assert.equal(row.type, null, row.path);
  const sloppy = profile.endsWith("Sloppy");
  assert.deepEqual(row.flags, sloppy ? ["async", "noStrict"] : ["async"], row.path);
  assert.deepEqual(row.modes, sloppy ? ["sloppy"] : ["sloppy", "strict"], row.path);
  assert.deepEqual(row.includes, ["asyncHelpers.js"], row.path);
  assert.deepEqual(row.harness, ["assert.js", "sta.js", "doneprintHandle.js", "asyncHelpers.js"], row.path);
  assert.deepEqual(row.features, row.features.includes("new.target")
    ? ["dynamic-import", "new.target"] : ["dynamic-import"], row.path);
}

export const namespaceScripts = Object.freeze(["asyncSpace", "asyncSpaceSloppy", "asyncSpaceStrict"]);
export const namespaceGraph = profile => profile === "moduleAsyncSpace" || namespaceScripts.includes(profile);
export const namespaceScript = row => row.flags.includes("noStrict") ? "asyncSpaceSloppy"
  : row.flags.includes("onlyStrict") ? "asyncSpaceStrict" : "asyncSpace";

export function validateNamespace(row, profile) {
  assert.equal(row.phase, "positive", row.path);
  assert.equal(row.type, null, row.path);
  assert.deepEqual(row.includes, [], row.path);
  assert.deepEqual(row.harness, ["assert.js", "sta.js", "doneprintHandle.js"], row.path);
  const features = ["dynamic-import", "Symbol", "Symbol.toStringTag", "Symbol.iterator", "Reflect",
    "export-star-as-namespace-from-module"];
  assert.ok(row.features.includes("dynamic-import") && row.features.every(f => features.includes(f)), row.path);
  if (profile === "moduleAsyncSpace") {
    assert.deepEqual(row.flags, ["generated", "module", "async"], row.path);
    assert.deepEqual(row.modes, ["module"], row.path);
  } else {
    assert.equal(profile, namespaceScript(row), row.path);
    const flag = profile === "asyncSpaceSloppy" ? "noStrict" : profile === "asyncSpaceStrict" ? "onlyStrict" : null;
    assert.deepEqual(row.flags, flag ? ["generated", flag, "async"] :
      row.flags.includes("generated") ? ["generated", "async"] : ["async"], row.path);
    assert.deepEqual(row.modes, flag ? [flag === "onlyStrict" ? "strict" : "sloppy"] : ["sloppy", "strict"], row.path);
  }
}

const entry = fileURLToPath(import.meta.url);
const args = ["--experimental-vm-modules", "--unhandled-rejections=strict", entry];

// Match the restricted host grammar in Test262ModuleSyntax.relative/fileFormat.
const dependencyName = /^\.\/[A-Za-z_$][\w$.-]*\.(?:js|mjs|json)$/;

// A dependency must be a named member of the already verified test tree.
// Fixtures are inputs only. A real test referenced by a cycle gets no
// extra credit when it appears as another module's dependency.
export const absentRequest = "./THIS_FILE_DOES_NOT_EXIST.js";

export function dependenciesFor(inventory, row, names, profile) {
  if (isClient(profile)) clientMetadata(row,profile,names);
  if (profile === "moduleShadow") shadowMetadata(row,profile,names);
  if (payload(profile)) return payloadInputs(inventory,row,names,profile);
  if (nativeScript(profile)) validateNativeScript(row,profile,names);
  if (deferredCall(profile)) validateDeferredCall(row,profile,names);
  if (deferredOrder(profile)) orderMetadata(row,profile,names);
  if (deferred(profile)) validateDeferred(row,profile,names);
  if (profile === "moduleSourceExport") validateExport(row,profile,names);
  if (sourceRealm(profile)) validateSourceRealm(row,profile,names);
  if (profile === "asyncSourceReject") {
    validateSourceReject(row);
    assert.ok(Array.isArray(names) && names.length <= 1, row.path);
    if (names.length) assert.match(names[0], /\.m?js$/);
  }
  if (profile === "moduleDeferredMissing") {
    const path = dirname(row.path) + "/missing.js";
    assert.ok(!inventory.files.has(path) && !inventory.auxiliary.has(path), "expected absent input " + path);
  }
  if (profile === "asyncMissing") {
    const path = dirname(row.path) + "/" + absentRequest.slice(2);
    assert.ok(!inventory.files.has(path) && !inventory.auxiliary.has(path), "expected absent input " + path);
    assert.deepEqual(names, [], row.path);
  }
  assert.ok(Array.isArray(names), "missing input manifest for " + row.path);
  // A stream's checked graph follows its profile's role order, including
  // nested imports. Computed import operands use first request order.
  // All remaining graphs use canonical lexicographic order.
  if (profile === cycleProfile) {
    validateCycle(row, names.map(specifier => ({ specifier })));
  } else if (streamProfiles.includes(profile)) {
    assert.equal(names.length, new Set(names).size, row.path);
    validateStream(row, profile, names.map(specifier => ({ specifier })));
  } else if (argumentScripts.includes(profile)) {
    assert.equal(names.length, new Set(names).size, row.path);
    assert.ok(names.length > 0 && names.length <= 2, row.path);
  } else assert.deepEqual(names, [...new Set(names)].sort(), row.path);
  return names.map(specifier => {
    if (optionScripts.includes(profile)) {
      assert.equal(names.length, 1, row.path);
      assert.equal(specifier, optionFixture(row.features.includes("json-modules")), row.path);
    } else assert.match(specifier, dependencyName);
    const path = dirname(row.path) + "/" + specifier.slice(2);
    assert.notEqual(row.path, path);
    const record = inventory.auxiliary.get(path) ?? inventory.files.get(path);
    assert.ok(record, "unregistered dependency " + path);
    return { specifier, path, sha256: record.sha256, source: inventory.read(record) };
  });
}

export function graphSources({ row, source, dependencies }) {
  return [["./" + basename(row.path), source], ...dependencies.map(d => [d.specifier, d.source])];
}

// The positive tests below require a single unambiguous binding. The
// pinned VM rejects these graphs during linking. Keep the complete
// diagnostic pinned to its entry point and outside matched coverage.
const moduleRoot = "test/language/module-code/";
const namespaceCases = [
  "namespace-unambiguous-if-export-star-as-from-and-import-star-as-and-export.js",
  "namespace-unambiguous-if-export-star-as-from.js",
  "namespace-unambiguous-if-import-star-as-and-export.js",
];
export const linkDiagnostics = new Map(namespaceCases.map(file => [
  moduleRoot + "ambiguous-export-bindings/" + file,
  "The requested module './" + file + "' contains conflicting star exports for name 'foo'",
]));
linkDiagnostics.set(moduleRoot + "instn-star-iee-multi-cycle-same-name.js",
  "Detected cycle while resolving name 'foo' in './instn-star-iee-multi-cycle-same-name-a_FIXTURE.js'");

// In this graph the namespace is the receiver, not the lookup base.
// Check the precise assertion failure only after a successful link.
export const superPath = moduleRoot + "namespace/internals/super-access-to-tdz-binding.js";
export const superMessage = "Expected a ReferenceError but got a TypeError";

export function observeModules(cases, harness) {
  const native = cases.filter(c => c.profile === "moduleSourceExport");
  const lazy = cases.filter(c => deferred(c.profile));
  const order = cases.filter(c => deferredOrder(c.profile));
  const values = cases.filter(c => payload(c.profile));
  const shadows = cases.filter(c => c.profile === "moduleShadow");
  const ordinary = cases.filter(c => c.profile !== "moduleShadow" && c.profile !== "moduleSourceExport" && !deferred(c.profile) &&
    !deferredOrder(c.profile) && !payload(c.profile));
  return runModules(ordinary, harness, false) + native.reduce((n,c) => n + observeSourceGraph(c,harness),0) +
    shadows.reduce((n,c) => n + observeShadow(c,harness),0) +
    lazy.reduce((n,c) => n + observeDeferred(c,harness),0) +
    order.reduce((n,c) => n + observeOrder(c,harness),0) +
    values.reduce((n,c) => n + observePayload(c,harness),0);
}

const sourceDormant = profile => ["dynamicSourceDormant","dynamicSourceClosure"].includes(profile);
export const dormant = profile => sourceDormant(profile) ||
  ["dynamicDormant","dynamicClosure","dynamicYieldStar"].includes(profile);

export function validateDormant(row,profile) {
  assert.deepEqual([row.phase,row.type], ["positive",null], row.path);
  assert.deepEqual(row.modes, ["sloppy","strict"], row.path);
  assert.deepEqual(row.harness, ["assert.js","sta.js"], row.path);
  assert.deepEqual(row.includes, [], row.path);
  if (sourceDormant(profile)) {
    assert.ok(row.path.startsWith("test/language/expressions/dynamic-import/syntax/valid/"),row.path);
    assert.deepEqual(row.flags,["generated"],row.path);
    assert.deepEqual(row.features,[
      "source-phase-imports","source-phase-imports-module-source","dynamic-import",
      ...(row.features.includes("async-iteration") ? ["async-iteration"] : []),
    ],row.path);
    return;
  }
  if (profile === "dynamicYieldStar") {
    assert.equal(row.path,"test/language/expressions/dynamic-import/assignment-expression/yield-star.js");
    assert.deepEqual(row.flags,[],row.path);
    assert.deepEqual(row.features,["dynamic-import"],row.path);
    return;
  }
  assert.deepEqual(row.flags, ["generated"], row.path);
  assert.deepEqual(row.features, [
    ...(row.features.includes("import-attributes") ? ["import-attributes"] : []),
    "dynamic-import",
    ...(row.features.includes("async-iteration") ? ["async-iteration"] : []),
  ], row.path);
}

export function observeDormant(cases, harness) {
  if (!cases.length) return 0;
  const tests = [];
  for (const { row, profile, source, dependencies } of cases) {
    assert.ok(dormant(profile), row.path);
    validateDormant(row,profile);
    assert.equal(dependencies, undefined, row.path);
    for (const mode of row.modes) {
      tests.push({ path: row.path, source, mode, harness: row.harness, dormant: true,
        closure: profile === "dynamicClosure" || profile === "dynamicSourceClosure" });
    }
  }
  const names = ["assert.js", "sta.js"];
  return run(tests, Object.fromEntries(names.map(name => [name, harness.get(name)])));
}

export function observeOptions(cases, harness) {
  if (!cases.length) return 0;
  const tests = optionCases(cases);
  const helpers = Object.fromEntries(["assert.js", "sta.js", "doneprintHandle.js"].map(n => [n, harness.get(n)]));
  return run(tests, helpers);
}

export function observeReuse(cases, harness) {
  const tests = [], helpers = {}, totals = { sync: 0, async: 0 };
  for (const { row, profile, source, dependencies } of cases) {
    assert.ok(Array.isArray(dependencies), row.path);
    const once = isOnce(profile) ? validateOnce(row,profile,dependencies) : null;
    const reuse = once ? null : validateReuse(row, profile, dependencies);
    const synchronous = once ? once.intrinsic : reuse.fresh;
    assert.ok(!(once ?? reuse).module, row.path);
    for (const name of row.harness) helpers[name] = harness.get(name);
    for (const mode of row.modes) {
      tests.push({ path: row.path, source, phase: "positive", mode, harness: row.harness,
        dependencies, reuse, once, asynchronous: !synchronous });
      totals[synchronous ? "sync" : "async"]++;
    }
  }
  if (tests.length) assert.equal(run(tests, helpers), totals.sync + totals.async);
  return totals;
}

export function observeActive(cases, harness, diagnostics = false) {
  if (!cases.length) return 0;
  const tests = activeTests(cases, diagnostics);
  const helpers = Object.fromEntries(["assert.js", "sta.js"].map(n => [n, harness.get(n)]));
  return run(tests, helpers);
}

export function observeImportScripts(cases, harness) {
  if (!cases.length) return 0;
  let native = 0;
  const helpers = {}, tests = [];
  for (const { row, source, dependencies, profile } of cases) {
    if (nativeScript(profile)) {
      native += observeNativeScript({row,source,dependencies,profile},harness);
      continue;
    }
    const stream = streamProfiles.includes(profile) ? validateStream(row,profile,dependencies) : null;
    const sourcePhase = profile === "asyncSourceReject";
    if (sourcePhase) {
      validateSourceReject(row);
      assert.ok(Array.isArray(dependencies) && dependencies.length <= 1, row.path);
      for (const { specifier, source } of dependencies) {
        assert.match(specifier, /\.m?js$/);
        // The native loader below only receives inert lines from the pinned fixture.
        assert.ok(source.split(/\r\n?|\n/).every(line => /^[ \t]*(?:\/\/[^\u2028\u2029]*)?$/.test(line)), row.path);
      }
    }
    const namespace = namespaceScripts.includes(profile);
    const argument = argumentScripts.includes(profile);
    const load = optionScripts.includes(profile) ? loadOptions(row, profile) : undefined;
    if (load) assert.deepEqual(dependencies.map(d => d.specifier), [load.fixture], row.path);
    const fulfillment = Boolean(load || stream) || argument || namespace || profile === "asyncThen" || profile === "asyncThenGlobal";
    assert.ok(fulfillment || sourcePhase || profile === "asyncDynamic" || profile === "asyncMissing", row.path);
    assert.equal(row.phase, "positive");
    assert.equal(row.type, null);
    if (argument) validateArgument(row, profile);
    else if (namespace) validateNamespace(row, profile);
    else if (!load && !stream) {
      assert.deepEqual(row.flags, ["generated", "async"], row.path);
      assert.deepEqual(row.modes, ["sloppy", "strict"], row.path);
    }
    const includes = stream ? (stream.helper ? [stream.helper] : []) : argument ? ["asyncHelpers.js"] : profile === "asyncThenGlobal" ? ["fnGlobalObject.js"] : [];
    assert.deepEqual(row.includes, includes, row.path);
    assert.deepEqual(row.harness, ["assert.js", "sta.js", "doneprintHandle.js", ...includes], row.path);
    for (const name of row.harness) helpers[name] = harness.get(name);
    assert.ok(Array.isArray(dependencies));
    if (profile === "asyncMissing") assert.deepEqual(dependencies, []);
    for (const mode of row.modes) {
      tests.push({ path: row.path, source, phase: row.phase, type: null, mode, harness: row.harness,
        dependencies, namespace, argument, load, stream, sourcePhase, asynchronous: true, rejection: !fulfillment, fulfillment, absent: profile === "asyncMissing" });
    }
  }
  return native + (tests.length ? run(tests, helpers) : 0);
}

function runModules(cases, harness, controlsOnly) {
  if (cases.length === 0) return 0;
  const helpers = {};
  const tests = cases.map(({ row, source, dependencies = [], profile, linkMessage, runtimeMessage, failedReaction, exportFailure = false }) => {
    assert.equal(exportFailure, exportedResource(row.path), row.path);
    if (exportFailure) assert.equal(profile, "moduleResourceHook", row.path);
    if (failedReaction !== undefined) {
      assert.ok(controlsOnly && row.path.startsWith("controls/async/"), row.path);
      assert.equal(failedReaction, true);
      assert.equal(row.phase, "positive");
      assert.ok(row.flags.includes("async"), row.path);
    }
    if (runtimeMessage !== undefined) {
      assert.equal(row.path, superPath);
      assert.equal(row.phase, "runtime");
      assert.equal(row.type, "Test262Error");
      assert.equal(runtimeMessage, superMessage);
    }
    if (linkMessage !== undefined) {
      assert.equal(row.phase, "resolution");
      assert.equal(typeof linkMessage, "string");
      assert.equal(linkMessage, linkDiagnostics.get(row.path));
    }
    assert.deepEqual(row.modes, ["module"]);
    assert.ok(row.flags.includes("module"));
    const resourceLoop = profile === "moduleAsyncForOfUsingDraft";
    if (resourceLoop) {
      forOfUsingDraftMetadata(row,profile,source);
      assert.deepEqual(dependencies,[],row.path);
    }
    const asynchronous = row.flags.includes("async");
    const once = isOnce(profile) ? validateOnce(row,profile,dependencies) : null;
    const reuse = isReuse(profile) ? validateReuse(row, profile, dependencies) : null;
    const metaConversion = profile === metaProfile;
    if (metaConversion) validateMeta(row,dependencies);
    const order = profile === "moduleOrderEdition" || profile === "moduleAsyncOrder";
    if (order) validateOrder(row);
    if (profile === "moduleAsyncSpace" && !controlsOnly) validateNamespace(row, profile);
    if (asynchronous) {
      if (controlsOnly && row.phase === "runtime") {
        assert.ok(row.path.startsWith("controls/") && row.type === "Test262Error", row.path);
      } else assert.equal(row.phase, "positive", row.path);
      assert.equal(new Set(row.flags).size, row.flags.length, row.path);
      assert.ok(row.flags.every(f => ["module", "async", "generated"].includes(f)), row.path);
      assert.ok(row.includes.length <= 1 &&
        row.includes.every(f => ["compareArray.js", "asyncHelpers.js", "fnGlobalObject.js"].includes(f)), row.path);
      assert.deepEqual(row.harness, ["assert.js", "sta.js", "doneprintHandle.js", ...row.includes], row.path);
    } else {
      assert.ok(!row.harness.includes("doneprintHandle.js"), row.path);
    }
    assert.ok(["parse", "resolution", "runtime", "positive"].includes(row.phase));
    if (row.phase === "positive") assert.equal(row.type, null);
    for (const name of row.harness) helpers[name] = harness.get(name);
    return { path: row.path, source, phase: row.phase, type: row.type,
      harness: row.harness, dependencies, linkMessage, runtimeMessage, asynchronous, failedReaction,
      imported: importValue(profile) ? importValueMetadata(row,profile) : null,
      exportFailure,
      client: isClient(profile) ? validateClient({row,profile,source,dependencies},harness) : null,
      objectCase: profile === "moduleObject" ? objectMetadata(row) : null,
      resource: ["moduleResourceHook","moduleResourceScope"].includes(profile) ? resourceMetadata(row,profile) : null,
      dfs: profile === "moduleDfs", overlap: profile === "moduleOverlap",
      cache: profile === "moduleCache" ? cacheMetadata(row) : null,
      log: schedule(profile) ? (asynchronous ? "logs" : "test262") : null,
      reuse, once, order, metaConversion, resourceLoop, rejectedOrder: profile === "moduleOrderEdition",
      computedKeys: profile === "moduleAsyncKeys",
      sourceRealm: sourceRealm(profile) ? validateSourceRealm(row,profile,dependencies) : null,
      jsonModules: ["moduleJSON", "moduleJSONProperty", "moduleAsyncJSON"].includes(profile),
      controlsOnly, localBindings: profile === "moduleBindings", namespace: profile === "moduleAsyncSpace", rejection: profile === "moduleAsyncDynamic",
      fulfillment: profile === "moduleAsyncThen" || profile === "moduleAsyncSpace" };
  });
  if (tests.some(t => t.exportFailure)) {
    assert.equal(tests.length, 1);
    const other = process.env.TEST262_TEMPORAL_NODE;
    assert.ok(other && isAbsolute(other), "expected pinned secondary runtime");
    run([{...tests[0],engine:"v26.15.1"}], helpers, other);
    return run([{...tests[0],engine:"v25.2.1"}], helpers);
  }
  return run(tests, helpers);
}

function run(tests, helpers, executable = process.execPath) {
  let flags = args;
  const refusal = t => ["nested", "empty", "unary", "covered"].includes(t.active);
  if (tests.some(refusal)) {
    assert.ok(tests.every(refusal));
    flags = ["--experimental-vm-modules", "--unhandled-rejections=throw", entry];
  }
  if (tests.some(t => t.rejectedOrder)) {
    assert.equal(tests.length, 1);
    flags = ["--experimental-vm-modules", "--unhandled-rejections=throw", entry];
  }
  const output = execFileSync(executable, flags, {
    input: JSON.stringify({ tests, helpers }), stdio: "pipe", encoding: "utf8", timeout: 90000,
    env: { ...process.env, NODE_OPTIONS: "" },
  });
  assert.equal(output, String(tests.length) + "\n");
  return tests.length;
}

// Paired Lean controls have the same source text as the Node inputs.
// Only a Test262Error counts as the intended failed assertion. A
// parser, loader or VM failure cannot stand in for that outcome.
function controls(name, count, asynchronous = false, comparison = false) {
  const file = new URL("../tests/" + name + ".lean", import.meta.url);
  const text = readFileSync(file, "utf8");
  const examples = [...text.matchAll(/^theorem (\w+) : probe r#"(.*)"# = some (true|false) := by kernel_rfl$/gm)]
    .filter(([,name]) => !name.startsWith("reject"));
  assert.equal(examples.length, count);
  return examples.map(([,name,source,result], i) => {
    const failed = i % 2 === 1;
    assert.equal(result, String(!failed));
    if (failed) assert.equal(name, examples[i-1][1] + "Wrong");
    const row = { path: "controls/" + name + ".js", flags: ["module"], modes: ["module"],
      harness: ["assert.js","sta.js"], phase: failed ? "runtime" : "positive",
      type: failed ? "Test262Error" : null };
    if (asynchronous) {
      row.path = "controls/async/" + name + ".js";
      row.flags.push("async");
      row.harness.push("doneprintHandle.js");
      row.includes = [];
      if (comparison) {
        row.harness.push("compareArray.js");
        row.includes.push("compareArray.js");
        if (failed) {
          row.phase = "positive";
          row.type = null;
          return { row, source, failedReaction: true };
        }
      }
    }
    return { row, source };
  });
}

// Use the same entry names and dependency sources as Lean. The entry
// name matters because a dependency can import the entry itself.
function liveControls(part, kind = "Live") {
  const family = "Test262" + kind + "Controls";
  const url = new URL("../tests/" + family + part + ".lean", import.meta.url);
  const lines = readFileSync(url, "utf8").split("\n").filter(s => s.startsWith("theorem "));
  assert.equal(lines.length, 20);
  let prior;
  return lines.map((line, i) => {
    const [, name, mode, files, result] =
      /^theorem (\w+) : probe (?:\.(plain|property|asynchronous) )?\[(.+)\] = some (true|false) := by kernel_rfl$/.exec(line);
    assert.equal(mode !== undefined, kind === "ModuleJSON");
    const failed = i % 2 === 1;
    assert.equal(result, String(!failed));
    const groups = [...files.matchAll(/⟨"(\.\/\w+\.(?:m?js|json))",r#"(.*?)"#⟩/g)];
    assert.equal(groups.map(g => g[0]).join(", "), files);
    const [entry, ...rest] = groups;
    assert.equal(entry[1], "./root.js");
    const dependencies = rest.map(([, specifier, source]) => ({ specifier, source }));
    if (failed) {
      assert.equal(name, prior.name + "Wrong");
      assert.equal(mode, prior.mode);
      assert.notEqual(entry[2], prior.source);
      assert.deepEqual(dependencies, prior.dependencies);
    } else prior = { name, mode, source: entry[2], dependencies };
    const row = { path: "controls/" + name + "/root.js", flags: ["module"], modes: ["module"],
      harness: ["assert.js","sta.js"], phase: failed ? "runtime" : "positive",
      type: failed ? "Test262Error" : null };
    if (kind === "ModuleJSON" && mode !== "asynchronous") {
      if (mode === "property") row.harness.push("propertyHelper.js");
      return { row, source: entry[2], dependencies,
        profile: mode === "property" ? "moduleJSONProperty" : "moduleJSON" };
    }
    if (kind === "ModuleBindings") return { row, source: entry[2], dependencies, profile: "moduleBindings" };
    if (kind === "ModuleGlobal") row.harness.push("fnGlobalObject.js");
    if (["ModuleAwaitKeys", "ModuleJSON", "ModuleTree", "ModuleDynamic", "ModuleThen", "ModuleImportSpace"].includes(kind)) {
      row.path = "controls/async/" + name + "/root.js";
      row.flags.push("async");
      row.harness.push("doneprintHandle.js");
      row.includes = [];
      if (kind !== "ModuleTree") {
        row.phase = "positive";
        row.type = null;
        return { row, source: entry[2], dependencies,
          profile: kind === "ModuleAwaitKeys" ? "moduleAsyncKeys" :
            kind === "ModuleJSON" ? "moduleAsyncJSON" : kind === "ModuleDynamic" ? "moduleAsyncDynamic" :
            kind === "ModuleImportSpace" ? "moduleAsyncSpace" : "moduleAsyncThen",
          failedReaction: failed || undefined };
      }
    }
    return { row, source: entry[2], dependencies };
  });
}

export function compareModules(harness) {
  const cases = [
    ...controls("Test262ModuleLocalControls", 36),
    ...[0,1].flatMap(i => liveControls(i)),
    ...[0,1].flatMap(i => liveControls(i, "ModuleGlobal")),
    ...[0,1,2].flatMap(i => liveControls(i, "ModuleNamespace")),
    ...[0,1,2].flatMap(i => liveControls(i, "ModuleMeta")),
    ...[0,1].flatMap(i => liveControls(i, "ModuleNames")),
    ...[0,1,2].flatMap(i => controls("Test262TlaControls" + i, 20)),
    ...[0,1].flatMap(i => controls("Test262ModuleAsyncControls" + i, 20, true)),
    ...controls("Test262ModuleJobsTicks", 20, true, true),
    ...controls("Test262ModuleJobsLoops", 20, true),
    ...liveControls(0, "ModuleBindings"),
    ...liveControls(0, "ModuleJSON"),
    ...liveControls(0, "ModuleAwaitKeys"),
    ...liveControls(0, "ModuleTree"),
    ...liveControls(0, "ModuleDynamic"),
    ...liveControls(0, "ModuleThen"),
    ...liveControls(0, "ModuleImportSpace"),
  ];
  assert.equal(new Set(cases.map(c => c.row.path)).size, cases.length);
  return runModules(cases, harness, true);
}

// Ask the native source-phase loader for the exact fixture bytes. Never
// send a path, host URL or executable source to the default loader.
function nativeSource(text) {
  const request = new vm.Script("name => import.source(name)", {
    importModuleDynamically: vm.constants.USE_MAIN_CONTEXT_DEFAULT_LOADER,
  }).runInThisContext({ timeout: 1000 });
  return request("data:text/javascript;base64," + Buffer.from(text, "utf8").toString("base64"));
}

function graph(context, test) {
  const main = "./" + basename(test.path);
  const sources = new Map([[main, test.source]]);
  for (const { specifier, source } of test.dependencies) {
    if (test.load) assert.equal(specifier, test.load.fixture, test.path);
    else assert.match(specifier, dependencyName);
    assert.ok(!sources.has(specifier));
    sources.set(specifier, source);
  }
  const modules = new Map();
  const evaluations = new Map();
  function evaluate(mod) {
    if (evaluations.has(mod)) return evaluations.get(mod);
    // A self-import may re-enter this hook before evaluate() returns.
    // Publish the capability first. The hook must await this same run.
    const { promise, resolve, reject } = Promise.withResolvers();
    evaluations.set(mod, promise);
    try { resolve(mod.evaluate({ timeout: 1000 })); }
    catch (error) { reject(error); }
    return promise;
  }
  const requests = [], opened = new Set(), returned = [], referrers = [], replies = [];
  let initialDependency;
  let unavailable = false;
  const sourceRequests = [], metadata = [];
  async function dynamic(name, _referrer, attrs, phase) {
    requests.push(name);
    if (test.client) {
      assert.equal(test.client,"moduleChain",test.path);
      assert.equal(_referrer,modules.get(main),test.path);
      assert.equal(phase,"evaluation",test.path);
      assert.deepEqual(Reflect.ownKeys(attrs),[],test.path);
    }
    if (test.imported) {
      assert.equal(_referrer,modules.get(main),test.path);
      assert.equal(phase,"evaluation",test.path);
      assert.deepEqual(Reflect.ownKeys(attrs),[],test.path);
      assert.equal(modules.has(name),false,test.path);
      if (test.imported.absent) {
        const error = new context.TypeError("unavailable bare specifier");
        replies.push({name,failed:true,result:error});
        throw error;
      }
    }
    if (test.overlap) {
      assert.equal(_referrer, modules.get(main), test.path);
      assert.equal(phase, "evaluation", test.path);
      assert.deepEqual(Reflect.ownKeys(attrs), [], test.path);
      assert.equal(modules.has(name), false, test.path);
    }
    if (test.dfs) {
      // The requesting module has no await. Finish its synchronous
      // component before returning the already evaluated sibling.
      assert.equal(phase,"evaluation",test.path);
      assert.deepEqual(Reflect.ownKeys(attrs),[],test.path);
      const child = modules.get(name);
      assert.ok(child,test.path);
      const complete = evaluations.get(modules.get(main));
      assert.ok(complete,test.path);
      await complete;
      assert.equal(child.status,"evaluated",test.path);
      replies.push({from:_referrer,child});
      return child;
    }
    if (test.cache) initialDependency = beforeImport(test,modules,modules.get(main),_referrer,name,attrs,phase);
    if (test.sourcePhase) {
      assert.equal(phase, "source", test.path);
      assert.deepEqual(Reflect.ownKeys(attrs), [], test.path);
      assert.equal(name, test.dependencies[0]?.specifier, test.path);
      const child = load(name, attrs);
      assert.equal(child.status, "unlinked", test.path);
      assert.deepEqual(child.moduleRequests, [], test.path);
      const pending = nativeSource(sources.get(name));
      sourceRequests.push(pending);
      try { await pending; }
      catch (error) {
        replies.push({ name, phase, error: error.name, code: error.code });
        throw error;
      }
      assert.fail("unexpected source object for a JavaScript module");
    }
    if (test.once || test.stream) referrers.push(_referrer);
    if (test.jsonModules) {
      assert.ok(json.has(name), "expected a static JSON import before the callback");
      assert.equal(modules.get(name)?.status, "evaluated", test.path);
    }
    if (test.absent && name === absentRequest) {
      unavailable = true;
      throw new TypeError("unavailable module " + name);
    }
    const child = load(name, attrs);
    if (test.reuse?.module) {
      assert.equal(_referrer, modules.get(main), test.path);
      assert.equal(child.status, "evaluated", test.path);
    } else {
      if (child.status === "unlinked") link(child);
      try {
        await evaluate(child);
        if (test.imported || test.stream) replies.push({ name, failed: false, result: child.namespace });
      } catch (error) {
        if (test.imported || test.stream) replies.push({ name, failed: true, result: error });
        throw error;
      }
    }
    if (test.client) replies.push(child.namespace);
    if (test.load || test.reuse || test.once || test.cache) returned.push(child.namespace);
    return child;
  }
  function verifyRequests() {
    if (test.client) return clientResults(test,modules.get(main),requests,opened,modules,replies,metadata);
    if (test.imported) return importValueResults(test,context,modules.get(main),requests,opened,modules,replies);
    if (test.objectCase) return objectResults(test, modules.get(main), requests, opened, modules);
    if (test.resource) return resourceResults(test, context, modules.get(main), requests, opened, modules);
    if (test.overlap) return overlapResults(test, modules.get(main), requests, opened, modules, evaluations);
    if (test.dfs) return dfsResults(test,modules.get(main),requests,modules,opened,replies);
    if (test.cache) return cacheResults(test,requests,opened,modules,initialDependency,returned);
    if (test.log) return scheduleResults(test,context,requests,opened,modules);
    if (test.sourcePhase) {
      const names = test.dependencies.map(d => d.specifier);
      assert.deepEqual(requests, names, test.path);
      assert.deepEqual([...opened], names, test.path);
      assert.equal(modules.size, names.length, test.path);
      assert.equal(evaluations.size, 0, test.path);
      assert.equal(sourceRequests.length, names.length, test.path);
      for (const name of names) assert.equal(modules.get(name).status, "unlinked", test.path);
      assert.deepEqual(replies, names.map(name => ({
        name, phase: "source", error: "SyntaxError", code: "ERR_SOURCE_PHASE_NOT_DEFINED",
      })), test.path);
      return;
    }
    if (test.metaConversion) return metaResults(test.path,main,requests,opened,modules,evaluations);
    if (test.stream) return streamResults(test,requests,modules,evaluations,replies,referrers);
    if (test.once) {
      const { target, intrinsic, module, dual, requests: count } = test.once;
      assert.deepEqual(requests,Array(count).fill(target),test.path);
      assert.deepEqual([...opened],module || dual ? [] : [target],test.path);
      assert.equal(modules.size,1,test.path);
      const child = modules.get(target);
      assert.equal(child.status,"evaluated",test.path);
      assert.deepEqual(child.moduleRequests.map(r => r.specifier),[],test.path);
      assert.equal(evaluations.size,1,test.path);
      assert.ok(evaluations.has(child),test.path);
      assert.equal(returned.length,count,test.path);
      assert.ok(!("then" in child.namespace),test.path);
      for (const ns of returned) assert.equal(ns,child.namespace,test.path);
      const moduleRequests = referrers.filter(ref => ref === child).length;
      assert.equal(moduleRequests,module || dual ? 4 : 0,test.path);
      assert.equal(referrers.length - moduleRequests,module ? 0 : intrinsic ? 1 : 4,test.path);
      for (const ref of referrers) assert.ok(ref === child || ref instanceof vm.Script,test.path);
      return child.namespace;
    }
    if (test.reuse) {
      const { fixture, module } = test.reuse;
      assert.deepEqual(requests, [fixture,fixture], test.path);
      assert.deepEqual([...opened], [fixture], test.path);
      const child = modules.get(fixture);
      assert.equal(child.status, "evaluated", test.path);
      assert.equal(modules.size, module ? 2 : 1, test.path);
      assert.equal(evaluations.size, 1, test.path);
      assert.ok(evaluations.has(module ? modules.get(main) : child), test.path);
      if (module) {
        assert.deepEqual(modules.get(main).moduleRequests.map(r => r.specifier), [fixture], test.path);
      }
      assert.equal(returned.length, 2, test.path);
      assert.ok(!("then" in child.namespace), test.path);
      for (const ns of returned) assert.equal(ns, child.namespace, test.path);
      return child.namespace;
    }
    if (test.load) {
      const { fixture, requests: count } = test.load;
      assert.deepEqual(requests, Array(count).fill(fixture), test.path);
      assert.deepEqual([...opened], [fixture], test.path);
      assert.equal(modules.size, 1, test.path);
      assert.equal(evaluations.size, 1, test.path);
      const target = modules.get(fixture);
      assert.ok(evaluations.has(target), test.path);
      assert.equal(target.status, "evaluated", test.path);
      assert.equal(returned.length, count, test.path);
      for (const ns of returned) assert.equal(ns, target.namespace, test.path);
      assert.equal(target.namespace.default, 262, test.path);
      assert.equal("then" in target.namespace, false, test.path);
      return;
    }
    if (test.order) {
      const tag = test.rejectedOrder ? "rejection" : "fulfillment";
      assert.deepEqual(requests, ["b", "a"].map(k => "./" + tag + "-order_" + k + "_FIXTURE.js"), test.path);
      assert.equal(test.dependencies.length, 5, test.path);
      assert.deepEqual([...opened].sort(), test.dependencies.map(d => d.specifier).sort(), test.path);
      const [leaf, parent] = requests.map(k => modules.get(k));
      for (const name of opened) {
        const failed = test.rejectedOrder && requests.includes(name);
        assert.equal(modules.get(name).status, failed ? "errored" : "evaluated", test.path);
      }
      if (test.rejectedOrder) {
        assert.equal(leaf.error, parent.error, test.path);
        assert.deepEqual(Array.from(leaf.error), [undefined, undefined], test.path);
      }
      return;
    }
    if (test.computedKeys) {
      assert.deepEqual(test.dependencies, [], test.path);
      assert.deepEqual(requests, [], test.path);
      assert.equal(opened.size, 0, test.path);
      return;
    }
    if (test.jsonModules) {
      const expected = test.dependencies.map(d => d.specifier).sort();
      assert.deepEqual([...opened].sort(), expected, test.path);
      assert.ok(json.size, test.path);
      assert.equal(requests.length, test.asynchronous ? 1 : 0, test.path);
      for (const specifier of expected) {
        const dep = modules.get(specifier);
        assert.equal(dep.status, "evaluated", test.path);
        if (!json.has(specifier)) continue;
        assert.deepEqual(Object.getOwnPropertyNames(dep.namespace), ["default"], test.path);
        assert.ok(Object.is(dep.namespace.default, json.get(specifier)), test.path);
      }
      return;
    }
    if (test.namespace) {
      const expected = test.dependencies.map(d => d.specifier).sort();
      assert.ok(expected.length, test.path);
      assert.equal(requests.length, 1, test.path);
      assert.ok(expected.includes(requests[0]), test.path);
      assert.deepEqual([...opened].sort(), expected, test.path);
      for (const dep of expected) assert.equal(modules.get(dep)?.status, "evaluated", test.path);
      assert.equal("then" in modules.get(requests[0]).namespace, false, test.path);
      return;
    }
    if (test.argument) {
      const expected = test.dependencies.map(d => d.specifier);
      assert.deepEqual(requests, expected, test.path);
      assert.deepEqual([...opened], expected, test.path);
      assert.equal(evaluations.size, expected.length, test.path);
      assert.equal(modules.size, expected.length, test.path);
      for (const name of expected) {
        const m = modules.get(name);
        assert.ok(evaluations.has(m), test.path);
        assert.equal(m.status, "evaluated", test.path);
        assert.equal("then" in m.namespace, false, test.path);
      }
      return;
    }
    if (test.fulfillment) {
      assert.equal(test.dependencies.length, test.mode ? 1 : 0, test.path);
      const target = test.mode ? test.dependencies[0].specifier : main;
      assert.deepEqual(requests, [target], test.path);
      assert.deepEqual([...opened], test.mode ? [target] : [], test.path);
      assert.equal(modules.get(target)?.status, "evaluated", test.path);
      assert.equal(modules.get(target).namespace.then, undefined, test.path);
      return;
    }
    if (!test.rejection) return;
    if (test.absent) {
      assert.ok(unavailable, test.path);
      assert.deepEqual(requests, [absentRequest], test.path);
    } else {
      // Throwing ToString prevents any host call. For all other failures
      // even a file which failed to parse must have been opened.
      assert.equal(requests.length, test.dependencies.length ? 1 : 0, test.path);
      assert.deepEqual([...opened].sort(), test.dependencies.map(d => d.specifier).sort(), test.path);
    }
  }
  const parseJSON = vm.runInContext("JSON.parse", context);
  const json = new Map();
  function load(specifier, attributes) {
    if (test.overlap || test.argument || test.reuse || test.once || test.stream) assert.deepEqual(Reflect.ownKeys(attributes), [], test.path);
    if (test.load) {
      assert.equal(specifier, test.load.fixture, test.path);
      assert.deepEqual(Reflect.ownKeys(attributes), test.load.json ? ["type"] : [], test.path);
    }
    if (specifier !== main) opened.add(specifier);
    assert.ok(sources.has(specifier), "unsupported module request " + specifier);
    const isJSON = specifier.endsWith(".json");
    assert.equal(isJSON, attributes.type === "json");
    if (test.jsonModules) {
      assert.deepEqual(Object.entries(attributes), isJSON ? [["type", "json"]] : [], test.path);
    }
    if (modules.has(specifier)) return modules.get(specifier);
    const text = sources.get(specifier);
    const options = { context, identifier: specifier };
    if (test.client) options.initializeImportMeta = (obj,referrer) => {
      assert.equal(referrer,modules.get(main),test.path);
      metadata.push(obj);
    };
    let mod;
    if (isJSON) {
      json.set(specifier, parseJSON(text));
      mod = new vm.SyntheticModule(["default"], function () {
        this.setExport("default", json.get(specifier));
      }, options);
    } else {
      mod = new vm.SourceTextModule(text, { ...options, importModuleDynamically: dynamic });
    }
    modules.set(specifier, mod);
    return mod;
  }
  const seen = new Set();
  function visit(mod) {
    if (seen.has(mod) || mod instanceof vm.SyntheticModule) return;
    seen.add(mod);
    const next = mod.moduleRequests.map(request => {
      assert.equal(request.phase, "evaluation");
      const child = load(request.specifier, request.attributes);
      if (test.argument || test.stream?.directEval || test.stream?.receiver) assert.equal(child, mod, test.path);
      visit(child);
      return child;
    });
    mod.linkRequests(next);
  }
  function link(mod) {
    visit(mod);
    if (mod instanceof vm.SourceTextModule) mod.instantiate();
  }
  return { sourceRequests, parse: () => load(main, {}), link, evaluate, dynamic, verifyRequests, timeline: { requests, replies } };
}

// The global-property model reserves the two helper names. Check that
// this realm really has that shape before evaluating the first module.
const globalIdentities = new vm.Script(`(() => {
  const g = fnGlobalObject();
  const inherited = ["__proto__", "constructor", "toString", "hasOwnProperty", "valueOf"];
  return g === globalThis && g === __globalObject && g === Function("return this;")() &&
    g === new Function("return this;")() && Object.isExtensible(g) &&
    inherited.every(k => k in g && !Object.hasOwn(g, k)) &&
    g.__proto__ === Object.getPrototypeOf(g);
})()`);

async function check(test, helpers) {
  const ctx = scriptContext();
  for (const name of test.harness) {
    assert.equal(typeof helpers[name], "string");
    const before = name === "fnGlobalObject.js" ? new Set(Object.getOwnPropertyNames(ctx)) : null;
    new vm.Script(helpers[name], { filename: "harness/" + name }).runInContext(ctx, { timeout: 1000 });
    if (before) {
      const added = Object.getOwnPropertyNames(ctx).filter(key => !before.has(key)).sort();
      assert.deepEqual(added, ["__globalObject", "fnGlobalObject"], test.path);
      assert.equal(globalIdentities.runInContext(ctx, { timeout: 1000 }), true, test.path);
    }
  }
  const verifyRealm = test.sourceRealm ? installSourceRealm(ctx,test) : null;
  if (test.options) return checkOptions(ctx, test);
  if (test.active) return checkActive(ctx, test);
  if (test.dormant) {
    const requests = [];
    const text = (test.mode === "strict" ? '"use strict";\n' : "") + test.source;
    const result = new vm.Script(text, {
      filename: test.path,
      importModuleDynamically(name) {
        requests.push(name);
        throw new Error("unexpected dynamic import");
      },
    }).runInContext(ctx, { timeout: 1000 });
    if (test.closure) {
      assert.equal(typeof result, "function", test.path);
      assert.equal(Object.getPrototypeOf(result), vm.runInContext("Object.getPrototypeOf(async () => {})", ctx), test.path);
    } else assert.equal(result, test.mode === "strict" ? "use strict" : undefined, test.path);
    await setImmediate();
    assert.deepEqual(requests, [], test.path);
    return;
  }
  if (test.jsonModules) {
    assert.ok(!("viaSecondModule" in ctx) && Object.isExtensible(ctx), test.path);
  }
  if (test.localBindings) {
    // In addition to the checked lowercase inventory, these names may
    // occur as unresolvable identifiers in forwarding modules.
    for (const letter of "ABCDEFGHIJKLMNOPQRSTUVWXYZ") {
      assert.ok(!(letter in ctx), "unexpected global binding " + letter);
    }
  }
  if (test.log) assert.ok(!(test.log in ctx),test.path);
  const { parse, link, evaluate, dynamic, verifyRequests, timeline, sourceRequests } = graph(ctx, test);
  if (test.exportFailure) return verifyExportFailure(ctx,test,{parse,link,evaluate,verifyRequests});
  if (test.phase === "positive") {
    let comparisons = test.rejection ? 1 : undefined;
    if (test.dfs) comparisons = 3;
    else if (test.imported) comparisons = test.imported.comparisons;
    else if (test.metaConversion) comparisons = 2;
    else if (test.stream) comparisons = test.stream.same;
    else if (test.once) comparisons = test.once.assertions;
    else if (test.reuse) comparisons = test.reuse.assertions;
    else if (test.load) comparisons = test.load.sameValue;
    else if (test.computedKeys || (test.jsonModules && test.asynchronous)) {
      comparisons = test.source.split("---*/").at(-1).match(/\bassert\s*\.\s*sameValue\s*\(/g)?.length;
      assert.ok(comparisons, test.path);
    } else if (test.argument) {
      const body = test.source.split("---*/").at(-1);
      comparisons = (2 + Number(/\bimport\s*\(\s*yield\s+42\b/.test(body))) * test.dependencies.length;
      assert.equal(body.match(/\bassert\s*\.\s*sameValue\s*\(/g)?.length, comparisons, test.path);
    } else if (test.namespace) {
      if (!test.controlsOnly) {
        comparisons = assertionCounts[test.path];
        assert.ok(Number.isSafeInteger(comparisons) && comparisons > 0, test.path);
      }
    } else if (test.fulfillment && !test.failedReaction) {
      const body = test.source.split("---*/").at(-1);
      comparisons = body.match(/\bassert\s*\.\s*sameValue\s*\(/g)?.length;
      assert.ok(comparisons, test.path);
    }
    const failure = test.computedKeys && test.failedReaction ? "catch-then-done" : test.failedReaction;
    const completed = test.order ? orderMonitor(ctx, test.path, test.rejectedOrder) : test.asynchronous
      ? completionMonitor(ctx, test.path, failure, comparisons, test.namespace, test.metaConversion || test.argument || test.sourcePhase || test.overlap || Boolean(test.client) || Boolean(test.resource) || Boolean(test.load || test.reuse || test.once || test.stream),
          test.sourcePhase || test.overlap ? 1 : test.client || test.resource ? 0 : undefined) : null;
    const record = test.load ? optionAssertions(ctx, test) : null;
    const verifyClient = test.client ? clientAssertions(ctx,test) : null;
    const verifyObject = test.objectCase ? objectAssertions(ctx,test) : null;
    const verifyResource = test.resource ? resourceAssertions(ctx, test) : null;
    const verifyOverlap = test.overlap ? overlapAssertions(ctx, test.path) : null;
    const verifyReuse = test.reuse ? reuseAssertions(ctx, test) : null;
    const verifyOnce = test.once ? onceAssertions(ctx,test) : null;
    const verifyMeta = test.metaConversion ? metaAssertions(ctx,test.path) : null;
    const verifyResourceLoop = test.resourceLoop ? monitorForOfUsing(ctx,test.path) : null;
    const verifyStream = test.stream ? streamAssertions(ctx,test,timeline) : null;
    let settled, result;
    if (test.mode) {
      const body = (test.mode === "strict" ? '"use strict";\n' : "") + test.source;
      const script = new vm.Script(body, {
        filename: test.path,
        importModuleDynamically(name, referrer, attrs, phase) {
          if (test.sourcePhase || test.argument || test.load || test.reuse || test.once || test.stream) assert.equal(referrer, script, test.path);
          return dynamic(name, referrer, attrs, phase);
        },
      });
      result = script.runInContext(ctx, { timeout: 1000 });
      verifyStream?.returned?.();
      if (test.argument) assert.equal(result, undefined, test.path);
      if (record) settled = record(result);
    } else {
      const mod = parse();
      if (test.resourceLoop || test.sourceRealm) assert.equal(mod.moduleRequests.length,0,test.path);
      link(mod);
      await evaluate(mod);
      assert.equal(mod.status, "evaluated", test.path);
    }
    if (test.sourcePhase) await Promise.allSettled(sourceRequests);
    if (completed) await completed();
    if (settled) await settled();
    if (test.reuse?.fresh || test.once?.intrinsic) await setImmediate();
    if (verifyClient) await verifyClient();
    const namespace = verifyRequests();
    verifyObject?.();
    verifyResource?.();
    verifyOverlap?.(namespace);
    verifyRealm?.();
    verifyResourceLoop?.(result);
    if (verifyReuse) await verifyReuse(result, namespace);
    if (verifyOnce) await verifyOnce(result, namespace);
    if (verifyMeta) await verifyMeta();
    if (verifyStream) await verifyStream(result,namespace);
    return;
  }
  assert.ok(["SyntaxError", "TypeError", "RangeError", "ReferenceError", "Test262Error"].includes(test.type));
  const ctor = vm.runInContext(test.type, ctx);
  const matches = err => err?.constructor === ctor && err instanceof ctor;
  if (test.phase === "parse") {
    assert.equal(test.type, "SyntaxError");
    assert.throws(parse, matches, test.path);
    return;
  }
  const mod = parse();
  if (test.phase === "resolution") {
    assert.equal(test.type, "SyntaxError");
    assert.throws(() => link(mod), err => matches(err) &&
      (test.linkMessage === undefined || err.message === test.linkMessage), test.path);
    return;
  }
  link(mod);
  await assert.rejects(evaluate(mod), err => matches(err) &&
    (test.runtimeMessage === undefined || err.message === test.runtimeMessage), test.path);
}

if (process.argv[1] === entry) {
  const { tests, helpers } = JSON.parse(readFileSync(0, "utf8"));
  for (const test of tests) {
    await check(test, helpers);
    if (test.sourceRealm) await check({...test,traceRealm:true},helpers);
  }
  console.log(tests.length);
}
