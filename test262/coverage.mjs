import assert from "node:assert/strict";
import { pin, sha256 } from "./inventory.mjs";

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

export function coverage(inventory, proofs, separate = []) {
  const rows = [], byPath = new Map(), divergent = new Map();
  for (const proof of [...proofs, ...separate]) {
    assert.ok(!byPath.has(proof.path), "duplicate proof " + proof.path);
    const row = inventory.files.get(proof.path);
    assert.ok(row, "foreign proof " + proof.path);
    assert.equal(row.sha256, proof.sha256, row.path);
    assert.deepEqual(row.modes, proof.modes, "partial proof " + row.path);
    byPath.set(row.path, proof);
  }
  const divergences = { files: separate.length, variants: 0 };
  for (const proof of separate) {
    const row = inventory.files.get(proof.path);
    if (proof.profile === "resolution") {
      assert.deepEqual([row.phase, row.type, row.modes], ["resolution", "SyntaxError", ["module"]]);
    } else if (proof.profile === "runtime") {
      assert.deepEqual([row.phase, row.type, row.modes], ["runtime", "ReferenceError", ["strict"]]);
    } else {
      assert.ok(["imports", "iterations"].includes(proof.profile));
      assert.deepEqual([row.phase, row.type], ["parse", "SyntaxError"]);
    }
    byPath.delete(row.path);
    divergent.set(row.path, proof);
    divergences.variants += row.modes.length;
  }
  const totals = empty(), sections = {}, phases = {}, pending = {}, modes = {};
  for (const row of inventory.files.values()) {
    const proof = byPath.get(row.path);
    const status = proof ? "proved" : "pending";
    const reason = proof?.profile ?? (divergent.has(row.path) ? "Engine disagreement" : queue(row));
    if (!proof) pending[reason] = (pending[reason] ?? 0) + 1;
    add(totals, row, proof);
    add(sections[row.section] ??= empty(), row, proof);
    add(phases[row.phase] ??= empty(), row, proof);
    for (const mode of row.modes) {
      const entry = modes[mode] ??= { required: 0, proved: 0 };
      entry.required++;
      if (proof) entry.proved++;
    }
    rows.push({ ...row, status, reason });
  }
  assert.equal(totals.proved, proofs.length);
  const digest = sha256(JSON.stringify(proofs.map(({ path, sha256, profile, modes, dependencies }) =>
    [path, sha256, profile, modes, ...(dependencies ?? [])]).sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0)));
  const summary = { revision: pin.revision, digest, fixtures: inventory.fixtures,
    helpers: inventory.helpers, totals, sections, phases, modes, pending, divergences };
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
