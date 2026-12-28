import assert from "node:assert/strict";
import { queueCoverage } from "./queue-proofs.mjs";
import { concatProfile, concatPath, concatMetadata, concatStepPath, validateConcatStep } from "./iterator-concat.mjs";
import { upsertProfile, upsertPath, upsertMetadata } from "./upsert.mjs";
import { temporalNode, temporalProfile, temporalMetadata } from "./temporal.mjs";
import { cyclePath, cycleProfile, validateCycle } from "./import-cycle.mjs";
import { datePaths, validateDate } from "./date-reentry.mjs";
import { reentryPaths, validateReentry } from "./iterator-reentry.mjs";
import { bindingPath, typedPath, validateBinding } from "./binding-resolution.mjs";
import { uninitializedDelete, validateDeleteDifference } from "./delete-reference.mjs";
import { changedProperty, validateProperty } from "./property-proof.mjs";
import { environmentChange, validateEnvironment } from "./assignment-env.mjs";
import { keyProfile, validateKeyDifference } from "./key-conversion.mjs";
import { publicationPath, publicationProfile, validatePublication } from "./eval-publication.mjs";
import { evalSpreadPath, validateEvalSpread } from "./call-eval-spread.mjs";
import { regionPath, regionProfile, validateRegionArgs } from "./species-region.mjs";
import { callTailPath, callTailProfile, validateCallTail } from "./call-tail.mjs";
import { tailPath, templateTailProfile, validateTemplateTail } from "./template-tail.mjs";
import { sumPath, validateSum } from "./sum-precise.mjs";
import { variantPath, validateVariant } from "./intl-variants.mjs";
import { regExpSetFoldPath, validateRegExpSetFold } from "./regexp-set-fold.mjs";
import { unicodeGap, validateUnicode } from "./identifiers.mjs";
import { diagnosticReason, isDiagnostic, validateDiagnostic } from "./diagnostics.mjs";
import { proxyWithDiagnostics, proxyWithProfile } from "./proxy-with.mjs";
import { evalDifferences, evalMetadata, evalPaths, evalProfile } from "./eval-arguments.mjs";
import { throwTypeProfile } from "./throw-type.mjs";
import { linkDiagnostics, superPath } from "./modules.mjs";
import { rejectMetadata } from "./iterator-reject.mjs";
import { concatLimit, noDiagnostic, rejectedClosePath, pin, sha256 } from "./inventory.mjs";

export const format = n => String(n).replace(/\B(?=(\d{3})+(?!\d))/g, ",");
export const percent = (n, d) => (100 * n / d).toFixed(4) + "%";

// Each pending file gets the first applicable bucket. This is a planning
// breakdown, not a claim that we know every missing semantic rule.
export function queue(row) {
  if (row.phase === "resolution") return "Module resolution error";
  if (row.phase === "runtime") return "Runtime exception";
  if (row.phase === "parse") return "Syntax or early error";
  if (row.flags.includes("raw")) return "Raw source";
  if (row.flags.includes("module")) return "Module";
  if (row.flags.includes("async")) return "Async completion";
  if (row.flags.some(f => f.startsWith("CanBlock"))) return "Agent blocking policy";
  if (row.includes.length) return "Additional harness";
  return "Synchronous script";
}

function empty() {
  return { files: 0, proved: 0, remaining: 0, variants: 0, provedVariants: 0 };
}

function add(group, row, proved) {
  group.files++;
  group.variants += row.modes.length;
  if (proved) {
    group.proved++;
    group.provedVariants += row.modes.length;
  } else {
    group.remaining++;
  }
}

export function coverage(inventory, proofs, separate = [], kernelOnly = [], diagnostics = []) {
  const rows = [], byPath = new Map(), divergent = new Map();
  const kernel = { files: 0, variants: 0, phases: {} };
  for (const proof of proofs) {
    assert.ok(!proxyWithDiagnostics.has(proof.path), "reserved Proxy disagreement " + proof.path);
  }
  for (const proof of [...proofs, ...separate, ...kernelOnly]) {
    assert.ok(!isDiagnostic(proof.path), "diagnostic cannot enter proof coverage " + proof.path);
    assert.ok(!byPath.has(proof.path), "duplicate proof " + proof.path);
    const row = inventory.files.get(proof.path);
    assert.ok(row, "foreign proof " + proof.path);
    if (concatProfile(proof.profile) || concatPath(row.path)) concatMetadata(row,proof.profile);
    if (upsertProfile(proof.profile) || upsertPath(row.path)) upsertMetadata(row,proof.profile);
    if (temporalProfile(proof.profile) || row.path.startsWith("test/built-ins/Temporal/")) temporalMetadata(row,proof.profile);
    assert.equal(row.sha256, proof.sha256, row.path);
    assert.deepEqual(row.modes, proof.modes, "partial proof " + row.path);
    byPath.set(row.path, proof);
    const phase = kernel.phases[row.phase] ??= { files: 0, variants: 0 };
    kernel.files++;
    phase.files++;
    kernel.variants += row.modes.length;
    phase.variants += row.modes.length;
  }
  const deferred = new Map();
  const findings = { files: diagnostics.length, variants: 0 };
  for (const proof of diagnostics) {
    const row = inventory.files.get(proof.path);
    assert.ok(row && !deferred.has(row.path), proof.path);
    validateDiagnostic(row, proof.profile);
    assert.equal(row.sha256, proof.sha256, row.path);
    assert.deepEqual(row.modes, proof.modes, row.path);
    deferred.set(row.path, diagnosticReason(proof.profile));
    findings.variants += row.modes.length;
  }
  const unobserved = { files: kernelOnly.length, variants: 0 };
  const missing = new Set();
  for (const proof of kernelOnly) {
    const row = inventory.files.get(proof.path);
    assert.ok(noDiagnostic.includes(row.path));
    if (row.path === cyclePath) {
      assert.equal(proof.profile,cycleProfile);
      assert.ok(Array.isArray(proof.dependencies), row.path);
      validateCycle(row,proof.dependencies);
    } else if (row.path === rejectedClosePath) {
      rejectMetadata(row,proof.profile);
    } else {
      assert.deepEqual([proof.profile, row.phase, row.type, row.modes],
        ["resourceErrors", "parse", "SyntaxError", ["sloppy", "strict"]]);
    }
    byPath.delete(row.path);
    missing.add(row.path);
    unobserved.variants += row.modes.length;
  }
  for (const path of noDiagnostic) assert.ok(!byPath.has(path), "missing engine result for " + path);
  const divergences = { files: separate.length, variants: 0 };
  for (const proof of separate) {
    const row = inventory.files.get(proof.path);
    if (evalProfile(proof.profile)) {
      evalMetadata(row, proof.profile);
      assert.ok(evalDifferences(proof.profile).includes(row.path));
    } else if (proof.profile === "proxyWith" || proof.profile === "proxyWithLog") {
      assert.equal(proxyWithProfile(row.path), proof.profile);
      const extra = proof.profile === "proxyWithLog" ? ["compareArray.js", "proxyTrapsHelper.js"] : [];
      assert.deepEqual([row.phase, row.type, row.includes, row.flags, row.modes],
        ["positive", null, extra, ["noStrict"], ["sloppy"]]);
    } else if (proof.profile === "resolution") {
      assert.deepEqual([row.phase, row.type, row.modes], ["resolution", "SyntaxError", ["module"]]);
    } else if (proof.profile === "moduleLive" || proof.profile === "moduleNamespace") {
      if (proof.profile === "moduleLive") assert.ok(linkDiagnostics.has(row.path));
      else assert.equal(row.path, superPath);
      assert.deepEqual([row.phase, row.type, row.includes, row.modes],
        ["positive", null, [], ["module"]]);
    } else if (proof.profile === "throwType" || proof.profile === "throwTypeHelper") {
      assert.equal(throwTypeProfile(row.path), proof.profile);
      const extra = proof.profile === "throwTypeHelper" ? ["propertyHelper.js", "wellKnownIntrinsicObjects.js"] : [];
      assert.deepEqual([row.phase, row.type, row.includes, row.modes],
        ["positive", null, extra, ["sloppy", "strict"]]);
    } else if (proof.profile === "arrayConcat") {
      assert.equal(row.path, concatLimit);
      assert.deepEqual([row.phase, row.type, row.includes, row.modes],
        ["positive", null, [], ["sloppy", "strict"]]);
    } else if (proof.profile === "iteratorConcatSteps") {
      validateConcatStep(row,proof.profile);
    } else if (proof.profile === "dateMutation") {
      validateDate(row);
    } else if (proof.profile === "iteratorResume") {
      validateReentry(row);
    } else if (proof.profile === "withCapture" || proof.profile === "withTyped") {
      validateBinding(row,proof.profile);
    } else if (proof.profile === "deleteReference") {
      validateDeleteDifference(row);
    } else if (["assignmentEnv","compoundEnv","updateEnv"].includes(proof.profile)) {
      validateEnvironment(row,proof.profile);
    } else if (proof.profile === "compoundAccess" || proof.profile === "updateAccess") {
      validateKeyDifference(row, proof.profile);
    } else if (proof.profile === "propertyEscapes") {
      assert.ok(changedProperty(row.path),row.path);
      validateProperty(row);
    } else if (publicationProfile(proof.profile)) {
      validatePublication(row,proof.profile);
    } else if (proof.profile === "evalSpread") {
      validateEvalSpread(row,proof.profile);
    } else if (proof.profile === regionProfile) {
      validateRegionArgs(row,proof.profile);
    } else if (callTailProfile(proof.profile) || callTailPath(row.path)) {
      validateCallTail(row,proof.profile);
    } else if (proof.profile === templateTailProfile) {
      validateTemplateTail(row,proof.profile);
    } else if (proof.profile === "editionMetadata") {
      validateSum(row);
    } else if (proof.profile === "intlGetter" || proof.profile === "intlBrand") {
      validateVariant(row,proof.profile);
    } else if (proof.profile === "regExpSetFold") {
      validateRegExpSetFold(row);
    } else if (proof.profile === "unicodeDeclarations") {
      assert.ok(unicodeGap.includes(row.path), row.path);
      validateUnicode(row);
    } else if (proof.profile === "classElements") {
      assert.deepEqual([row.phase, row.type, row.includes, row.modes],
        ["positive", null, ["compareArray.js"], ["sloppy", "strict"]]);
    } else if (proof.profile === "runtime") {
      assert.deepEqual([row.phase, row.type, row.modes], ["runtime", "ReferenceError", ["strict"]]);
    } else {
      assert.ok(["imports", "iterations", "resourceErrors"].includes(proof.profile));
      assert.deepEqual([row.phase, row.type], ["parse", "SyntaxError"]);
    }
    byPath.delete(row.path);
    divergent.set(row.path, proof);
    divergences.variants += row.modes.length;
  }
  for (const path of byPath.keys()) {
    assert.ok(!callTailPath(path) && path !== evalSpreadPath && path !== bindingPath && path !== typedPath, "unexpected credit for " + path);
    assert.ok(path !== concatStepPath && !reentryPaths.includes(path) && !datePaths.includes(path) && path !== uninitializedDelete && !environmentChange(path) && !changedProperty(path) && !keyProfile(path) && !publicationPath(path) && !tailPath(path) && !regionPath(path) && !sumPath(path) && !variantPath(path) && !regExpSetFoldPath(path) && !unicodeGap.includes(path), "unexpected credit for " + path);
  }
  for (const path of evalPaths) assert.ok(!byPath.has(path), "unexpected credit for " + path);
  const totals = empty(), sections = {}, phases = {}, pending = {}, modes = {};
  // A synchronous Script can examine an async function's source or properties.
  // Count the requested executions independently of the proof profile's name.
  const asyncVariants = { scripts: 0, modules: 0 };
  const iteratorConcat = { node:temporalNode, files:0, observations:0 };
  const upsert = { node:temporalNode, files:0, observations:0 };
  const temporal = { node:temporalNode, files:0, observations:0 };
  for (const row of inventory.files.values()) {
    const proof = byPath.get(row.path);
    const status = proof ? "proved" : "pending";
    const reason = proof?.profile ?? deferred.get(row.path) ?? (missing.has(row.path) ? "No engine result"
      : divergent.has(row.path) ? "Engine disagreement" : queue(row));
    if (proof && concatProfile(proof.profile)) {
      iteratorConcat.files++;
      iteratorConcat.observations += row.modes.length;
    }
    if (proof && upsertProfile(proof.profile)) {
      upsert.files++;
      upsert.observations += row.modes.length;
    }
    if (proof && temporalProfile(proof.profile)) {
      temporal.files++;
      temporal.observations += row.modes.length;
    }
    if (!proof) pending[reason] = (pending[reason] ?? 0) + 1;
    add(totals, row, proof);
    add(sections[row.section] ??= empty(), row, proof);
    add(phases[row.phase] ??= empty(), row, proof);
    for (const mode of row.modes) {
      const entry = modes[mode] ??= { required: 0, proved: 0 };
      entry.required++;
      if (proof) entry.proved++;
      if (proof && row.flags.includes("async")) {
        if (mode === "module") asyncVariants.modules++;
        else asyncVariants.scripts++;
      }
    }
    rows.push({ ...row, status, reason });
  }
  assert.equal(totals.proved, proofs.length);
  assert.equal(kernel.files, totals.proved + divergences.files + unobserved.files);
  assert.equal(kernel.variants, totals.provedVariants + divergences.variants + unobserved.variants);
  for (const phase of Object.keys(phases)) kernel.phases[phase] ??= { files: 0, variants: 0 };
  const digest = sha256(JSON.stringify(proofs.map(({ path, sha256, profile, modes, dependencies }) =>
    [path, sha256, profile, modes, ...(dependencies ?? [])]).sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0)));
  const summary = { revision: pin.revision, digest, fixtures: inventory.fixtures,
    queue: queueCoverage(proofs,diagnostics),
    helpers: inventory.helpers, totals, sections, phases, modes, asyncVariants, temporal, upsert, iteratorConcat, pending, divergences, unobserved, findings, kernel };
  return { summary, rows };
}

export function validateLabel(label) {
  assert.match(label, /^[a-zA-Z0-9 .+/-]{1,44}$/, "invalid milestone name");
}

export function history(previous, summary, label) {
  assert.equal(previous.revision, summary.revision, "start a new series for a new Test262 revision");
  const { files, variants, proved, provedVariants } = summary.totals;
  assert.equal(previous.files, files, "file denominator changed");
  assert.equal(previous.variants, variants, "variant denominator changed");
  const points = previous.points.slice();
  for (const p of points) {
    validateLabel(p.label);
    assert.match(p.digest, /^[\da-f]{64}$/);
    assert.ok(Number.isInteger(p.proved) && p.proved >= 0 && p.proved <= files);
    assert.ok(Number.isInteger(p.provedVariants) && p.provedVariants >= p.proved &&
      p.provedVariants <= Math.min(2 * p.proved, variants));
  }
  const last = points.at(-1);
  if (last?.digest === summary.digest) {
    assert.equal(last.proved, proved);
    assert.equal(last.provedVariants, provedVariants);
  } else {
    assert.ok(label, "proof set changed, record a new milestone with --record");
    validateLabel(label);
    assert.ok(!points.some(p => p.label === label), "use a distinct milestone name");
    points.push({ label, proved, provedVariants, digest: summary.digest });
  }
  return { revision: summary.revision, files, variants, points };
}
