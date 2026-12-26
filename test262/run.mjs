import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { inventory, project } from "./inventory.mjs";
import { verify, suggest } from "./check.mjs";
import { coverage, history } from "./coverage.mjs";
import { publish } from "./publish.mjs";

const args = process.argv.slice(2);
const label = args[0] === "--record" ? args[1] : undefined;
const discover = args[0] === "--suggest";
assert.ok(!args.length || (discover && args.length === 1) || (label && args.length === 2),
  "usage: node test262/run.mjs [--record MILESTONE | --suggest]");
const json = name => JSON.parse(readFileSync(join(project, "test262", name + ".json")));
const start = performance.now();
const corpus = inventory();
const inventoryMs = Math.round(performance.now() - start);
if (discover) {
  console.log(JSON.stringify({ candidates: suggest(corpus) }, null, 2));
} else {
  const result = verify(corpus, json("targets"));
  const metrics = coverage(corpus, result.proofs);
  const summary = metrics.summary;
  assert.equal(result.observations, summary.totals.provedVariants, "differential count mismatch");
  const series = history(json("history"), summary, label);
  const report = {
    schema: "js-lean.test262/1", summary, ...result, inventoryMs,
    totalMs: Math.round(performance.now() - start),
  };
  const out = resolve(process.env.TEST262_OUT || join(project, "artifacts/test262"));
  publish(metrics, series, report, out, Boolean(label));
  console.log(JSON.stringify({ ...summary.totals, observations: result.observations,
    inventoryMs, replayMs: report.replayMs, totalMs: report.totalMs, directory: out }));
}
