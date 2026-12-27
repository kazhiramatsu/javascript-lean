import assert from "node:assert/strict";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { inventory, project } from "./inventory.mjs";
import { prepare, prove, verify, suggest } from "./check.mjs";
import { receive } from "./parts.mjs";
import { coverage, history, validateLabel } from "./coverage.mjs";
import { publish } from "./publish.mjs";
import { latest, render } from "../scripts/proof-trends.mjs";
import { performanceGraph, progressGraph, timingStats, writeReplayGraph } from "./replay-graph.mjs";

const args = process.argv.slice(2);
const label = args[0] === "--record" ? args[1] : undefined;
const discover = args[0] === "--suggest";
const worker = args[0] === "--worker";
const collect = args[0] === "--collect";
assert.ok(!args.length || (discover && args.length === 1) || (label && args.length === 2)
  || ((worker || collect) && args.length === 3 && /^\d+$/.test(args[2])
    && (!worker || /^\d+$/.test(args[1]))),
  "usage: node test262/run.mjs [--record MILESTONE | --suggest | --worker INDEX COUNT | --collect DIRECTORY COUNT]");
if (label) validateLabel(label);
const json = name => JSON.parse(readFileSync(join(project, "test262", name + ".json")));
const out = resolve(process.env.TEST262_OUT || join(project, "artifacts/test262"));
const start = performance.now();
const corpus = inventory();
const inventoryMs = Math.round(performance.now() - start);
const differences = json("divergences");
if (discover) {
  const candidates = suggest(corpus);
  const pending = new Set(differences.groups.flatMap(g => g.files));
  for (const profile of Object.keys(candidates)) {
    candidates[profile] = candidates[profile].filter(path => !pending.has(path));
  }
  console.log(JSON.stringify({ candidates, divergences: differences.groups, kernelOnly: differences.noDiagnostic }, null, 2));
} else {
  const count = worker || collect ? Number(args[2]) : 1;
  const work = prepare(corpus, json("targets"), differences, count);
  if (worker) {
    const result = prove(work, Number(args[1]), ({ stage, completed, batches }) => {
      console.error("Test262", completed + "/" + batches, stage);
    });
    mkdirSync(out, { recursive: true });
    writeFileSync(join(out, "worker-" + result.worker + ".json"), JSON.stringify(result) + "\n");
    console.log(JSON.stringify({ worker: result.worker, count, batches: result.batches.length,
      totalMs: result.totalMs, inventoryMs }));
  } else {
    // Only a local, fresh, complete replay may record a milestone. The
    // collector has no mechanism to update tracked counts or history.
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
    const parts = collect ? receive(resolve(args[1]), count) : [prove(work, 0, draw)];
    if (last) draw({ ...last, stage: "Comparing with Node.js", ms: Math.round(performance.now() - start) });
    const result = verify(work, parts);
    const metrics = coverage(corpus, result.proofs, result.differences.proofs, result.kernelOnly.proofs);
    const summary = metrics.summary;
    assert.equal(result.observations, summary.totals.provedVariants, "differential count mismatch");
    assert.equal(result.differences.observations, summary.divergences.variants);
    const series = history(json("history"), summary, label);
    const controllerMs = Math.round(performance.now() - start);
    const report = {
      schema: "js-lean.test262/1", summary, ...result, inventoryMs, controllerMs,
      totalMs: controllerMs + (collect ? Math.max(...result.workerMs) : 0),
    };
    report.timing = timingStats(report);
    const chart = performanceGraph(report);
    const areas = latest(corpus.files, series, report);
    publish(metrics, series, report, out, Boolean(label));
    render(areas, series, Boolean(label));
    writeReplayGraph(out, chart);
    last = undefined;
    console.log(JSON.stringify({ ...summary.totals, observations: result.observations,
      inventoryMs, replayMs: report.replayMs, totalMs: report.totalMs, directory: out }));
  }
}
