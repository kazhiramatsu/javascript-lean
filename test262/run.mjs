import assert from "node:assert/strict";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { inventory, project } from "./inventory.mjs";
import { isDiagnostic, unobservedDiagnosticModes } from "./diagnostics.mjs";
import { prepare, prove, verify, suggest } from "./check.mjs";
import { receive } from "./parts.mjs";
import { checkCompositionIndex } from "./flow-proofs.mjs";
import { coverage, history } from "./coverage.mjs";
import { options } from "./options.mjs";
import { checkDifferenceLinks, publish } from "./publish.mjs";
import { latest, render } from "../scripts/proof-trends.mjs";
import { performanceGraph, progressGraph, timingStats, writeReplayGraph } from "./replay-graph.mjs";

const { label, record, discover, worker, collect, preview, count, item } = options(process.argv.slice(2));
const json = name => JSON.parse(readFileSync(join(project, "test262", name + ".json")));
const out = resolve(process.env.TEST262_OUT || join(project, "artifacts/test262"));
const start = performance.now();
// Review workers intentionally produce a new index. Only check the
// committed one for workers running a full non-preview workflow.
if (worker && process.env.TEST262_REVIEW === "0") {
  checkCompositionIndex(JSON.parse(readFileSync(join(project, "docs/test262/summary.json"), "utf8")));
}
const corpus = inventory();
const inventoryMs = Math.round(performance.now() - start);
const differences = json("divergences");
if (discover) {
  const candidates = suggest(corpus);
  const pending = new Set(differences.groups.flatMap(g => g.files));
  for (const profile of Object.keys(candidates)) {
    candidates[profile] = candidates[profile].filter(path => !pending.has(path) && !isDiagnostic(path));
  }
  console.log(JSON.stringify({ candidates, divergences: differences.groups, kernelOnly: differences.noDiagnostic }, null, 2));
} else {
  const work = prepare(corpus, json("targets"), differences, count);
  if (!worker || Number(item) === 0) checkDifferenceLinks(work);
  if (worker) {
    const result = await prove(work, Number(item), ({ stage, completed, batches }) => {
      console.error("Test262", completed + "/" + batches, stage);
    }, process.env.TEST262_JOBS);
    mkdirSync(out, { recursive: true });
    writeFileSync(join(out, "worker-" + result.worker + ".json"), JSON.stringify(result) + "\n");
    console.log(JSON.stringify({ worker: result.worker, count, jobs: result.jobs, batches: result.batches.length,
      totalMs: result.totalMs, inventoryMs }));
  } else {
    // Previews use the same full verification as collection. A draft
    // goes only to a new directory in the report artifact.
    let last;
    const draw = update => {
      last = update;
      writeReplayGraph(out, progressGraph(update));
    };
    // The shared worker directory admits only checked JSON files. A
    // single local run can safely expose intermediate batch progress.
    if (!collect) process.once("exit", code => {
      if (code && last) draw({ ...last, stage: "Stopped before publication",
        ms: Math.round(performance.now() - start) });
    });
    const parts = collect ? receive(resolve(item), count) : [await prove(work, 0, draw)];
    if (last) draw({ ...last, stage: "Comparing with Node.js", ms: Math.round(performance.now() - start) });
    const result = await verify(work, parts);
    const metrics = coverage(corpus, result.proofs, result.differences.proofs, result.kernelOnly.proofs,
      result.diagnostics.proofs);
    const summary = metrics.summary;
    assert.equal(result.observations, summary.totals.provedVariants, "differential count mismatch");
    assert.deepEqual(result.iteratorConcat,summary.iteratorConcat.files ? summary.iteratorConcat : null,
      "Iterator.concat execution count or runtime mismatch");
    assert.deepEqual(result.collatorResolution,summary.collatorResolution.files ? summary.collatorResolution : null,
      "Collation execution count or runtime mismatch");
    assert.deepEqual(result.localeMinimize,summary.localeMinimize.files ? summary.localeMinimize : null,
      "Locale minimization execution count or runtime mismatch");
    assert.deepEqual(result.casePlane,summary.casePlane.files ? summary.casePlane : null,
      "Unicode 17 casing execution count or runtime mismatch");
    assert.deepEqual(result.emoji17,summary.emoji17.files ? summary.emoji17 : null,
      "Unicode 17 emoji execution count or runtime mismatch");
    assert.deepEqual(result.numberingSystems,summary.numberingSystems.files ? summary.numberingSystems : null,
      "numbering system catalog execution count or runtime mismatch");
    assert.deepEqual(result.intlPlural,summary.intlPlural.files ? summary.intlPlural : null,
      "Intl.PluralRules execution count or runtime mismatch");
    assert.deepEqual(result.upsert,summary.upsert.files ? summary.upsert : null,
      "upsert execution count or runtime mismatch");
    assert.deepEqual(result.temporal,summary.temporal.files ? summary.temporal : null,
      "Temporal execution count or runtime mismatch");
    assert.equal(result.asyncObservations, summary.asyncVariants.scripts, "async Script execution count");
    assert.equal(result.asyncModuleObservations, summary.asyncVariants.modules, "async Module execution count");
    assert.equal(result.differences.observations, summary.divergences.variants);
    assert.equal(result.diagnostics.unobserved, unobservedDiagnosticModes(result.diagnostics.proofs));
    assert.equal(result.diagnostics.observations + result.diagnostics.unobserved, summary.findings.variants);
    const series = history(json("history"), summary, label);
    const controllerMs = Math.round(performance.now() - start);
    const report = {
      schema: "js-lean.test262/1", summary, ...result, inventoryMs, controllerMs,
      totalMs: controllerMs + (collect ? Math.max(...result.workerMs) : 0),
    };
    report.timing = timingStats(report);
    const chart = performanceGraph(report);
    const areas = latest(corpus.files, series, report);
    const proposal = preview ? join(out, "proposal") : undefined;
    if (preview) {
      mkdirSync(out, { recursive: true });
      mkdirSync(proposal); // Refuse to mix an earlier draft or follow a link.
      for (const path of ["docs/benchmarks", "docs/test262", "test262"]) {
        mkdirSync(join(proposal, path), { recursive: true });
      }
    }
    publish(metrics, series, report, out, record, proposal);
    render(areas, series, record, proposal);
    writeReplayGraph(out, chart);
    last = undefined;
    console.log(JSON.stringify({ ...summary.totals, observations: result.observations,
      inventoryMs, replayMs: report.replayMs, totalMs: report.totalMs, directory: out }));
  }
}
