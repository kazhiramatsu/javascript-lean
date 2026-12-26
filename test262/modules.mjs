// Run module observations under the pinned Node VM flag in a child.
// A parse-negative case never reaches linking. The loader accepts only
// explicitly supplied same-directory sources, with no filesystem fallback.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { basename, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import vm from "node:vm";

const entry = fileURLToPath(import.meta.url);
const args = ["--experimental-vm-modules", "--unhandled-rejections=strict", entry];

// A dependency must be a named member of the already verified test tree.
// Fixtures are inputs only. A real test referenced by a cycle gets no
// extra credit when it appears as another module's dependency.
export function dependenciesFor(inventory, row, names) {
  assert.ok(Array.isArray(names), "missing input manifest for " + row.path);
  assert.deepEqual(names, [...new Set(names)].sort(), row.path);
  return names.map(specifier => {
    assert.match(specifier, /^\.\/[a-zA-Z0-9_.-]+\.(js|json)$/);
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

export function observeModules(cases, harness) {
  if (cases.length === 0) return 0;
  const helpers = {};
  const tests = cases.map(({ row, source, dependencies = [] }) => {
    assert.deepEqual(row.modes, ["module"]);
    assert.ok(row.flags.includes("module") && !row.flags.includes("async"));
    assert.ok(["parse", "resolution", "runtime"].includes(row.phase));
    for (const name of row.harness) helpers[name] = harness.get(name);
    return { path: row.path, source, phase: row.phase, type: row.type,
      harness: row.harness, dependencies };
  });
  const output = execFileSync(process.execPath, args, {
    input: JSON.stringify({ tests, helpers }), stdio: "pipe", encoding: "utf8", timeout: 90000,
  });
  assert.equal(output, String(tests.length) + "\n");
  return tests.length;
}

function graph(context, test) {
  const main = "./" + basename(test.path);
  const sources = new Map([[main, test.source]]);
  for (const { specifier, source } of test.dependencies) {
    assert.match(specifier, /^\.\/[a-zA-Z0-9_.-]+\.(js|json)$/);
    assert.ok(!sources.has(specifier));
    sources.set(specifier, source);
  }
  const modules = new Map();
  const parseJSON = vm.runInContext("JSON.parse", context);
  const json = new Map();
  function load(specifier, attributes) {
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
      mod = new vm.SourceTextModule(text, { ...options,
        async importModuleDynamically(name, _referrer, attrs) {
          const child = load(name, attrs);
          link(child);
          await child.evaluate({ timeout: 1000 });
          return child;
        },
      });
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
  return { parse: () => load(main, {}), link };
}

async function check(test, helpers) {
  const ctx = vm.createContext();
  for (const name of test.harness) {
    assert.equal(typeof helpers[name], "string");
    new vm.Script(helpers[name], { filename: "harness/" + name }).runInContext(ctx, { timeout: 1000 });
  }
  assert.ok(["SyntaxError", "TypeError", "RangeError", "ReferenceError", "Test262Error"].includes(test.type));
  const ctor = vm.runInContext(test.type, ctx);
  const matches = err => err?.constructor === ctor && err instanceof ctor;
  const { parse, link } = graph(ctx, test);
  if (test.phase === "parse") {
    assert.equal(test.type, "SyntaxError");
    assert.throws(parse, matches, test.path);
    return;
  }
  const mod = parse();
  if (test.phase === "resolution") {
    assert.equal(test.type, "SyntaxError");
    assert.throws(() => link(mod), matches, test.path);
    return;
  }
  link(mod);
  await assert.rejects(mod.evaluate({ timeout: 1000 }), matches, test.path);
}

if (process.argv[1] === entry) {
  const { tests, helpers } = JSON.parse(readFileSync(0, "utf8"));
  for (const test of tests) await check(test, helpers);
  console.log(tests.length);
}
