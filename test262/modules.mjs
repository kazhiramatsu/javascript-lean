// Run module observations under the pinned Node VM flag in a child.
// A parse-negative case never reaches linking. The loader accepts only
// explicitly supplied same-directory sources, with no filesystem fallback.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { basename, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import vm from "node:vm";
import { completionMonitor } from "./jobs.mjs";
import { scriptContext } from "./realm.mjs";

const entry = fileURLToPath(import.meta.url);
const args = ["--experimental-vm-modules", "--unhandled-rejections=strict", entry];

// Match the restricted host grammar in Test262ModuleSyntax.relative/fileFormat.
const dependencyName = /^\.\/[A-Za-z_$][\w$.-]*\.(?:js|mjs|json)$/;

// A dependency must be a named member of the already verified test tree.
// Fixtures are inputs only. A real test referenced by a cycle gets no
// extra credit when it appears as another module's dependency.
export const absentRequest = "./THIS_FILE_DOES_NOT_EXIST.js";

export function dependenciesFor(inventory, row, names, profile) {
  if (profile === "asyncMissing") {
    const path = dirname(row.path) + "/" + absentRequest.slice(2);
    assert.ok(!inventory.files.has(path) && !inventory.auxiliary.has(path), "expected absent input " + path);
    assert.deepEqual(names, [], row.path);
  }
  assert.ok(Array.isArray(names), "missing input manifest for " + row.path);
  assert.deepEqual(names, [...new Set(names)].sort(), row.path);
  return names.map(specifier => {
    assert.match(specifier, dependencyName);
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
  return runModules(cases, harness, false);
}

export function observeImportScripts(cases, harness) {
  if (!cases.length) return 0;
  const helpers = {}, tests = [];
  for (const { row, source, dependencies, profile } of cases) {
    const fulfillment = profile === "asyncThen" || profile === "asyncThenGlobal";
    assert.ok(fulfillment || profile === "asyncDynamic" || profile === "asyncMissing", row.path);
    assert.equal(row.phase, "positive");
    assert.equal(row.type, null);
    assert.deepEqual(row.flags, ["generated", "async"], row.path);
    assert.deepEqual(row.modes, ["sloppy", "strict"], row.path);
    const includes = profile === "asyncThenGlobal" ? ["fnGlobalObject.js"] : [];
    assert.deepEqual(row.includes, includes, row.path);
    assert.deepEqual(row.harness, ["assert.js", "sta.js", "doneprintHandle.js", ...includes], row.path);
    for (const name of row.harness) helpers[name] = harness.get(name);
    assert.ok(Array.isArray(dependencies));
    if (profile === "asyncMissing") assert.deepEqual(dependencies, []);
    for (const mode of row.modes) {
      tests.push({ path: row.path, source, phase: row.phase, type: null, mode, harness: row.harness,
        dependencies, asynchronous: true, rejection: !fulfillment, fulfillment, absent: profile === "asyncMissing" });
    }
  }
  return run(tests, helpers);
}

function runModules(cases, harness, controlsOnly) {
  if (cases.length === 0) return 0;
  const helpers = {};
  const tests = cases.map(({ row, source, dependencies = [], profile, linkMessage, runtimeMessage, failedReaction }) => {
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
    const asynchronous = row.flags.includes("async");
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
      rejection: profile === "moduleAsyncDynamic", fulfillment: profile === "moduleAsyncThen" };
  });
  return run(tests, helpers);
}

function run(tests, helpers) {
  const output = execFileSync(process.execPath, args, {
    input: JSON.stringify({ tests, helpers }), stdio: "pipe", encoding: "utf8", timeout: 90000,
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
    const [, name, files, result] =
      /^theorem (\w+) : probe \[(.+)\] = some (true|false) := by kernel_rfl$/.exec(line);
    const failed = i % 2 === 1;
    assert.equal(result, String(!failed));
    const groups = [...files.matchAll(/⟨"(\.\/\w+\.(?:m?js))",r#"(.*?)"#⟩/g)];
    assert.equal(groups.map(g => g[0]).join(", "), files);
    const [entry, ...rest] = groups;
    assert.equal(entry[1], "./root.js");
    const dependencies = rest.map(([, specifier, source]) => ({ specifier, source }));
    if (failed) {
      assert.equal(name, prior.name + "Wrong");
      assert.notEqual(entry[2], prior.source);
      assert.deepEqual(dependencies, prior.dependencies);
    } else prior = { name, source: entry[2], dependencies };
    const row = { path: "controls/" + name + "/root.js", flags: ["module"], modes: ["module"],
      harness: ["assert.js","sta.js"], phase: failed ? "runtime" : "positive",
      type: failed ? "Test262Error" : null };
    if (kind === "ModuleGlobal") row.harness.push("fnGlobalObject.js");
    if (kind === "ModuleTree" || kind === "ModuleDynamic" || kind === "ModuleThen") {
      row.path = "controls/async/" + name + "/root.js";
      row.flags.push("async");
      row.harness.push("doneprintHandle.js");
      row.includes = [];
      if (kind === "ModuleDynamic" || kind === "ModuleThen") {
        row.phase = "positive";
        row.type = null;
        return { row, source: entry[2], dependencies,
          profile: kind === "ModuleDynamic" ? "moduleAsyncDynamic" : "moduleAsyncThen",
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
    ...liveControls(0, "ModuleTree"),
    ...liveControls(0, "ModuleDynamic"),
    ...liveControls(0, "ModuleThen"),
  ];
  assert.equal(new Set(cases.map(c => c.row.path)).size, cases.length);
  return runModules(cases, harness, true);
}

function graph(context, test) {
  const main = "./" + basename(test.path);
  const sources = new Map([[main, test.source]]);
  for (const { specifier, source } of test.dependencies) {
    assert.match(specifier, dependencyName);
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
  const requests = [], opened = new Set();
  let unavailable = false;
  async function dynamic(name, _referrer, attrs) {
    requests.push(name);
    if (test.absent && name === absentRequest) {
      unavailable = true;
      throw new TypeError("unavailable module " + name);
    }
    const child = load(name, attrs);
    if (child.status === "unlinked") link(child);
    await evaluate(child);
    return child;
  }
  function verifyRequests() {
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
    if (specifier !== main) opened.add(specifier);
    assert.ok(sources.has(specifier), "unsupported module request " + specifier);
    const isJSON = specifier.endsWith(".json");
    assert.equal(isJSON, attributes.type === "json");
    if (modules.has(specifier)) return modules.get(specifier);
    const text = sources.get(specifier);
    const options = { context, identifier: specifier };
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
      visit(child);
      return child;
    });
    mod.linkRequests(next);
  }
  function link(mod) {
    visit(mod);
    if (mod instanceof vm.SourceTextModule) mod.instantiate();
  }
  return { parse: () => load(main, {}), link, evaluate, dynamic, verifyRequests };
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
  const { parse, link, evaluate, dynamic, verifyRequests } = graph(ctx, test);
  if (test.phase === "positive") {
    let comparisons = test.rejection ? 1 : undefined;
    if (test.fulfillment && !test.failedReaction) {
      const body = test.source.split("---*/").at(-1);
      comparisons = body.match(/\bassert\s*\.\s*sameValue\s*\(/g)?.length;
      assert.ok(comparisons, test.path);
    }
    const completed = test.asynchronous
      ? completionMonitor(ctx, test.path, test.failedReaction, comparisons) : null;
    if (test.mode) {
      const body = (test.mode === "strict" ? '"use strict";\n' : "") + test.source;
      new vm.Script(body, { filename: test.path, importModuleDynamically: dynamic })
        .runInContext(ctx, { timeout: 1000 });
    } else {
      const mod = parse();
      link(mod);
      await evaluate(mod);
      assert.equal(mod.status, "evaluated", test.path);
    }
    if (completed) await completed();
    verifyRequests();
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
  for (const test of tests) await check(test, helpers);
  console.log(tests.length);
}
