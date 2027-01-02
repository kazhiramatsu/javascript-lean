import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { orderConflicts, conflictPaths } from "./deferred-order.mjs";
import ordered from "./deferred-order.json" with { type:"json" };
import manifest from "./source-graphs.json" with { type: "json" };
import { exportConflict, exportMessage } from "./source-native.mjs";
import { checkDifferenceLinks, differences } from "./publish.mjs";
import { evalPaths } from "./eval-arguments.mjs";
import { bindingPath, typedPath } from "./binding-resolution.mjs";
import { uninitializedDelete } from "./delete-reference.mjs";
import { rejectedClosePath } from "./inventory.mjs";
import { temporalProfile } from "./temporal.mjs";
import { compositionCoverage } from "./flow-proofs.mjs";
import { cyclePath } from "./import-cycle.mjs";

const coverage = new URL("./coverage.jq", import.meta.url);

test("the entire controller gate compiles and runs every group", () => {
  // Compile the actual filter without input. This also catches jq bytecode
  // limits on a runner that would otherwise reach the final collector.
  execFileSync("jq", ["--argjson", "findings", "[]", "-f", fileURLToPath(coverage), "/dev/null"]);
  const filter = readFileSync(coverage, "utf8");
  const definitions = [...filter.matchAll(/^def (\w+):$/gm)].map(m => m[1]);
  // These predicates consume individual rows or a slice of a receipt.
  // Only the controller groups below take the full, top-level receipt.
  const helpers = ["stopsBeforeEntry", "checkedEarlyErrors", "checkedDiagnostic"];
  assert.deepEqual(definitions.slice(0, helpers.length), helpers);
  const groups = definitions.slice(helpers.length);
  const controller = filter.slice(filter.indexOf("def summaryAndTools:"));
  for (const helper of helpers) assert.match(controller, new RegExp("\\b" + helper + "\\b"));
  const calls = [...filter.matchAll(/^(?:and )?\((\w+) or error\(/gm)].map(m => m[1]);
  assert.ok(groups.length > 1);
  assert.deepEqual(calls, groups);
});

test("the collector agrees with the native Temporal assignment for every target", () => {
  const script = readFileSync(coverage, "utf8");
  const rules = script.match(/^  def temporalGroup:[^]*?;\n  def temporalProgram:[^]*?;$/m)?.[0];
  assert.ok(rules);
  const targets = JSON.parse(readFileSync(new URL("./targets.json",import.meta.url),"utf8"));
  const inputs = Object.entries(targets).filter(([,paths]) => paths.length)
    .map(([profile,paths]) => ({profile,paths,native:temporalProfile(profile)}));
  const check = rules + "\n" + `
    [.[] | .native as $expected | .profile as $profile |
      if ($profile | temporalGroup) != $expected then {profile:$profile}
      else .paths[] | select(temporalProgram != $expected) | {profile:$profile,path:.}
      end] | .[:10]`;
  const errors = JSON.parse(execFileSync("jq",["-c",check],{input:JSON.stringify(inputs)}));
  assert.deepEqual(errors,[]);
});

test("the published file gates agree with the manifest before replay starts", () => {
  const script = readFileSync(coverage, "utf8");
  const read = name => JSON.parse(readFileSync(new URL(name + ".json", import.meta.url), "utf8"));
  const { groups, noDiagnostic } = read("divergences");
  const targets = read("targets");
  const affected = groups.flatMap(g => g.files);
  assert.equal(new Set(affected).size,affected.length);
  for (const [category,files] of [["divergences",affected],["unobserved",noDiagnostic]]) {
    assert.ok(script.includes(".summary." + category + ".files == " + files.length + " and "),category);
  }
  const gates = [...script.matchAll(/[.]profiles[.]([A-Za-z0-9]+)[.]files (>=|==) ([0-9]+)(?![0-9])/g)];
  assert.ok(gates.length > 100);
  for (const [,profile,op,n] of gates) {
    const count = targets[profile]?.length;
    assert.ok(op === "==" ? count === Number(n) : count >= Number(n), profile + " has " + count + " files");
  }
});

test("deferred namespace parsing and suspended cycles have independent evidence", () => {
  const summary = {revision:"fixture",divergences:{files:7,variants:7},unobserved:{files:0,variants:0}};
  const separate = Object.keys(orderConflicts).flatMap(profile => conflictPaths(profile).map(path => {
    const {sha256} = ordered[path].files["./"+path.split("/").at(-1)];
    const cycle = profile === "moduleDeferredComponent";
    const dynamic = profile === "moduleDeferredDelivery", async = dynamic || cycle;
    const helpers = dynamic ? ["compareArray.js"] : [];
    return {profile,row:{path,phase:"positive",type:null,modes:["module"],sha256,
      flags:async ? ["module","async"] : ["module"], includes:helpers,
      harness:async ? ["assert.js","sta.js","doneprintHandle.js",...helpers] : ["assert.js","sta.js"],
      features:cycle ? ["import-defer","top-level-await","dynamic-import","promise-with-resolvers"] :
        ordered[path].top ? ["import-defer","top-level-await"] : ["import-defer"],
      status:"pending",reason:"Engine disagreement"}};
  }));
  const work = {separate,kernelOnly:[],diagnostics:[]};
  checkDifferenceLinks(work);
  const rendered = differences(summary,separate.map(r => r.row));
  for (const {profile,row} of separate) {
    assert.equal(rendered.split("/fixture/"+row.path+")").length,2);
    assert.throws(() => checkDifferenceLinks({...work,separate:[{profile,row:{...row,sha256:"wrong"}}]}));
  }
  assert.ok(rendered.includes(orderConflicts.moduleDeferredIdentity.message));
  assert.ok(rendered.includes(orderConflicts.moduleDeferredComponent.actual.join(" → ")));
});

test("the source-phase re-export retains its link diagnostic in the report", () => {
  const summary = {revision:"fixture",divergences:{files:1,variants:1},unobserved:{files:0,variants:0}};
  const row = {path:exportConflict,phase:"positive",type:null,modes:["module"],
    sha256:manifest[exportConflict].sha256,flags:["module"],includes:[],harness:["assert.js","sta.js"],
    features:["source-phase-imports","source-phase-imports-module-source"],
    status:"pending",reason:"Engine disagreement"};
  const receipt = {row,profile:"moduleSourceExport"};
  const work = {separate:[receipt],kernelOnly:[],diagnostics:[]};
  checkDifferenceLinks(work);
  assert.throws(() => checkDifferenceLinks({...work,separate:[receipt,receipt]}), /duplicate pending source/);
  assert.throws(() => checkDifferenceLinks({...work,separate:[{row,profile:"unknown"}]}), /unclassified disagreement/);
  assert.throws(() => checkDifferenceLinks({...work,separate:[{...receipt,row:{...row,includes:["x.js"]}}]}));
  const rendered = differences(summary,[row]);
  assert.equal(rendered.split("/fixture/"+row.path+")").length,2);
  assert.ok(rendered.includes(exportMessage));
  assert.throws(() => differences(summary,[{...row,path:row.path+".unknown"}]));
});

test("publication lists every eval, deleted binding, receiver and unobserved cycle once", () => {
  const affected = [...evalPaths, uninitializedDelete, bindingPath, typedPath];
  const rows = [...affected, cyclePath, rejectedClosePath].map(path => ({
    path, phase: "positive", status: "pending",
    reason: path === cyclePath || path === rejectedClosePath ? "No engine result" : "Engine disagreement",
    modes: evalPaths.has(path) || path === bindingPath || path === typedPath ? ["sloppy"] : ["sloppy","strict"],
  }));
  const output = differences({
    revision:"fixture", divergences:{ files:affected.length, variants:evalPaths.size + 4 },
    unobserved:{ files:2, variants:4 },
  }, rows);
  for (const {path} of rows) assert.equal(output.split("/fixture/" + path + ")").length,2,path);
  assert.match(output,/Property absent, global is `true`/);
  assert.match(output,/Strict callback throws TypeError/);
  assert.match(output,/original mapper error survives the close rejection/);
  assert.match(output,/Both imports reject with the same Error/);
});

// The final controller gate is an independent check on the receipts.
// Positive templates certify both Script modes with a universal theorem.
// Syntax errors require a violation and a VM halt for every requested mode.
test("the kernel-only gate keeps the composed iterator-close proof outside the match total", () => {
  const filter = readFileSync(coverage, "utf8");
  const prelude = filter.slice(filter.indexOf("def stopsBeforeEntry:"), filter.indexOf("def checkedEarlyErrors:"));
  const rule = "kernelEvidence(.summary.composition.profiles)";
  assert.ok(filter.includes("and " + rule));
  const composition = compositionCoverage([], []);
  assert(Object.hasOwn(composition.profiles, "asyncIteratorClose"));
  const base = { "Case3.proved": [] };
  const pair = { ...base, "Case3.composed": ["propext"] };
  const row = { path: rejectedClosePath, profile: "asyncIteratorClose", audit: pair };
  const cycle = { path: cyclePath, profile: "asyncDynamicCycle",
    audit: Object.hasOwn(composition.profiles, "asyncDynamicCycle") ? pair : base };
  const check = (...proofs) => execFileSync("jq", ["-e", prelude + rule], {
    input: JSON.stringify({ summary: { composition }, kernelOnly: { proofs } }),
    stdio: "pipe", encoding: "utf8",
  });
  assert.equal(check(row, cycle), "true\n");
  for (const audit of [base, { ...base, "Case4.composed": [] }, { ...pair, "Case3.proved": ["sorryAx"] },
    { ...pair, "Case3.extra": [] }, { "Case3.composed": [] }])
    assert.throws(() => check({ ...row, audit }), /unexpected kernel-only audit/);
});

test("paired disagreements require both registered goals on distinct source identities", () => {
  const script = readFileSync(coverage, "utf8");
  const prelude = script.slice(script.indexOf("def stopsBeforeEntry:"), script.indexOf("def checkedEarlyErrors:"));
  const composition = compositionCoverage([], []);
  assert.deepEqual(composition.profiles.typedSpeciesRegionArgs, { files: 0, variants: 0 });
  for (const [profile, modes] of [
    ["typedSpeciesRegionArgs", ["sloppy", "strict"]], ["templateTailStrict", ["strict"]],
    ["evalPreflight", ["sloppy", "strict"]], ["evalPreflightSloppy", ["sloppy"]],
  ]) {
    const rule = `pairedDifferences($registry; "${profile}"; ${JSON.stringify(modes)})`;
    assert.ok(script.includes("and " + rule));
    const composed = Object.hasOwn(composition.profiles, profile);
    const row = id => ({
      profile, path: "test/" + id + ".js", modes,
      audit: { ["Case" + id + ".proved"]: [], ...(composed ? { ["Case" + id + ".composed"]: ["propext"] } : {}) },
    });
    const a = row(12), b = row(13);
    const samples = [
      [a, b], [a], [a, b, row(14)], [a, { ...b, path: a.path }], [a, { ...b, audit: a.audit }],
      [a, { ...b, modes: modes.includes("strict") ? ["sloppy"] : ["strict"] }],
      [a, { ...b, audit: { ...b.audit, "Case13.proved": ["sorryAx"] } }],
      [a, { ...b, audit: { "Case13.proved": [], "Case14.composed": [] } }],
      [a, { ...b, audit: composed ? { "Case13.proved": [] } : { ...b.audit, "Case13.composed": [] } }],
    ];
    const filter = prelude + ".profiles as $registry | .samples | map({differences:{proofs:.}} | " + rule + ")";
    const accepted = JSON.parse(execFileSync("jq", ["-c", filter], {
      input: JSON.stringify({ profiles: composition.profiles, samples }),
    }));
    assert.deepEqual(accepted, samples.map((_, i) => i === 0));
  }
});

test("the CI gate checks universal and per-mode disagreement receipts", () => {
  const script = readFileSync(coverage, "utf8");
  const gate = script.match(/^  and (\(\.summary\.composition\.profiles as \$flow \| all\(\.differences\.proofs\[\];\n[\s\S]*?)(?=\n  and )/m);
  assert.ok(gate, "missing CI disagreement check");
  const composition = compositionCoverage([], []);
  const prelude = script.slice(script.indexOf("def stopsBeforeEntry:"), script.indexOf("def checkedEarlyErrors:"));
  const check = (...proofs) => execFileSync("jq", ["-e", prelude + gate[1]], {
    input: JSON.stringify({ summary: { composition }, differences: { proofs } }), stdio: "pipe", encoding: "utf8",
  });
  const both = { path: "test/x.js", modes: ["sloppy", "strict"], audit: { "Case42.proved": ["propext"] } };
  const split = { "Case42.sloppy": [], "Case42.strict": [] };
  const pair = { ...both.audit, "Case42.composed": [] };
  const universal = ["dynamicDeferredDormant","dynamicDeferredClosure","dynamicDeferredLeaf","asyncDeferredAbrupt",
    "classElements", "arrayConcat", "throwType", "throwTypeHelper", "deleteReference", "typedSpeciesRegionArgs", "evalSpread",
    "compoundAccess", "editionMetadata", "methodConstructors"]
    .map(profile => ({ ...both, profile, audit: Object.hasOwn(composition.profiles, profile) ? pair : both.audit }));
  const stopped = { ...split, "Case42.sloppyStop": [], "Case42.strictStop": ["propext"] };
  assert.equal(check(...universal, { ...both, profile: "imports", audit: stopped }), "true\n");
  for (const profile of ["imports", "resourceErrors", "iterations"]) {
    const row = { ...both, profile, audit: stopped };
    for (const audit of [split, { ...stopped, "Case42.strictStop": ["sorryAx"] },
      { ...stopped, "Case52.strictStop": [] }, { ...stopped, "Case42.proved": [] }])
      assert.throws(() => check({ ...row, audit }), /unexpected disagreement audit/);
  }
  for (const profile of ["moduleLive", "moduleNamespace", "moduleDeferred"]) {
    const row = { ...both, profile, modes: ["module"], audit: pair };
    assert.equal(check(row), "true\n");
    for (const changed of [{ modes: ["strict"] }, { audit: both.audit },
      { audit: { ...pair, "Case42.composed": ["Quot.sound"] } }])
      assert.throws(() => check({ ...row, ...changed }), /unexpected disagreement audit/);
  }
  for (const receipt of universal) {
    if (receipt.audit === pair) {
      for (const audit of [both.audit, { "Case42.composed": [] }, { ...both.audit, "Case43.composed": [] },
        { ...pair, "Case42.extra": [] }, { ...pair, "Case42.composed": ["Classical.choice"] },
        { ...pair, "Case42.proved": ["Quot.sound"] }])
        assert.throws(() => check({ ...receipt, audit }), /unexpected disagreement audit/);
    } else {
      assert.throws(() => check({ ...receipt, audit: pair }), /unexpected disagreement audit/);
    }
    for (const invalid of [{ audit: split }, { audit: {} }, { audit: { "Case42.strict": [] } },
      { modes: ["strict"] }, { modes: ["strict", "sloppy"] }]) {
      assert.throws(() => check({ ...receipt, ...invalid }), /unexpected disagreement audit/);
    }
  }
  for (const [profile, mode] of [["runtime", "strict"], ["resolution", "module"]]) {
    const original = { ["Case42." + mode]: [] };
    const row = { ...both, profile, modes: [mode], audit: { ...original, ["Case42." + mode + "Run"]: [] } };
    for (const audit of [original, { ...original, ["Case43." + mode + "Run"]: [] },
      { ...original, ["Case42." + mode + "Run"]: ["Classical.choice"] }])
      assert.throws(() => check({ ...row, audit }), /unexpected disagreement audit/);
    assert.equal(check(row), "true\n");
    assert.throws(() => check({ ...row, audit: both.audit }), /unexpected disagreement audit/);
  }
  assert.throws(() => check({ ...both, profile: "unclassified", audit: split }), /unexpected disagreement audit/);
  for (const profile of ["proxyWith", "proxyWithLog", "annexNested", "asyncEvalParams", "generatorEvalParams", "syncEvalParams", "assignmentEnv", "compoundEnv", "updateEnv", "withCapture", "withTyped", "callTailSloppy"]) {
    const composed = Object.hasOwn(composition.profiles, profile);
    const receipt = { ...both, profile, modes: ["sloppy"], audit: composed ? pair : both.audit };
    assert.equal(check(receipt), "true\n");
    assert.throws(() => check({ ...receipt, audit: composed ? both.audit : pair }), /unexpected disagreement audit/);
    if (composed) {
      for (const audit of [{ ...both.audit, "Case43.composed": [] }, { ...pair, "Case42.composed": ["sorryAx"] }])
        assert.throws(() => check({ ...receipt, audit }), /unexpected disagreement audit/);
    }
    for (const invalid of [{ audit: split }, { modes: both.modes }, { modes: ["strict"] },
      { audit: { "Case42.sloppy": [] } }]) {
      assert.throws(() => check({ ...receipt, ...invalid }), /unexpected disagreement audit/);
    }
  }
  const strict = { ...both, profile: "callTailStrict", modes: ["strict"] };
  assert.equal(check(strict), "true\n");
  for (const invalid of [{ audit: split }, { modes: both.modes }, { modes: ["sloppy"] },
    { audit: { "Case42.strict": [] } }]) {
    assert.throws(() => check({ ...strict, ...invalid }), /unexpected disagreement audit/);
  }
  assert.throws(() => check({ ...both, profile: "resourceErrors" }), /unexpected disagreement audit/);
});
