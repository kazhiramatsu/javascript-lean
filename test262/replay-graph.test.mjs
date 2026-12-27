import { parseUsage } from "../tests/lean-resources.mjs";
import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, readdirSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { meter, progressGraph, performanceGraph, timingStats, writeReplayGraph } from "./replay-graph.mjs";

test("diagnostics get a separate progress row and never enter the credited count", () => {
  const tasks = [{ cases: [0, 1], lane: "diagnostics", profile: "promiseTryEdition" }];
  const snapshots = [];
  const progress = meter(tasks, s => snapshots.push(s), () => 0);
  progress.checked(tasks[0]);
  const last = snapshots.at(-1);
  assert.deepEqual(last.lanes.map(l => l.checked), [0, 0, 0, 2]);
  assert.match(progressGraph(last), /Separate diagnostics/);
});

const tasks = [
  { cases: [1,2,3], lane: "review", profile: "a" },
  { cases: [4], lane: "differences", profile: "b" },
  { cases: [5,6], lane: "kernelOnly", profile: "c" },
];

test("progress snapshots distinguish all three lanes and reject a skipped batch", () => {
  let time = 1000;
  const snapshots = [];
  const m = meter(tasks, s => snapshots.push(s), () => time);
  assert.equal(snapshots[0].completed, 0);
  assert.deepEqual(snapshots[0].lanes.map(r => r.total), [3,1,2]);
  assert.throws(() => m.checked(tasks[1]));
  m.checked(tasks[0]);
  assert.throws(() => m.checked(tasks[0]));
  assert.deepEqual(snapshots[0].lanes.map(r => r.checked), [0,0,0]);
  assert.deepEqual(snapshots[1].lanes.map(r => r.checked), [3,0,0]);
  time += 20000;
  m.checked(tasks[1]);
  assert.equal(snapshots.at(-1).ms, 20000);
  m.checked(tasks[2]);
  const last = snapshots.at(-1);
  assert.deepEqual(last.lanes.map(r => r.checked), [3,1,2]);
  assert.equal(last.completed, last.batches);
  assert.match(progressGraph(last), /Coverage is pending/);
  m.stage("Stopped <here> & now");
  assert.match(progressGraph(snapshots.at(-1)), /Stopped &lt;here&gt; &amp; now/);
});

test("preparation reports compiled modules and audited files without crediting any case", () => {
  const snapshots = [];
  let time = 0;
  const m = meter(tasks, s => snapshots.push(s), () => time);
  m.preparing("modules",1,99);
  m.preparing("modules",2,99);
  assert.equal(snapshots.length,2);
  time += 20000;
  m.preparing("modules",3,99);
  assert.match(progressGraph(snapshots.at(-1)), /Lean modules built  3 \/ 99/);
  m.preparing("modules",99,99);
  m.preparing("audits",1,2);
  m.preparing("audits",2,2);
  assert.match(progressGraph(snapshots.at(-1)), /Audit files checked  2 \/ 2/);
  assert.ok(snapshots.every(s => s.completed === 0 && s.lanes.every(r => r.checked === 0)));
  assert.throws(() => m.preparing("audits",3,2));
  m.checked(tasks[0]);
  assert.throws(() => m.preparing("modules",1,2));
});

test("a progress update replaces only the local chart", () => {
  const root = mkdtempSync(join(tmpdir(), "js-lean-graph-"));
  try {
    const m = meter(tasks, s => writeReplayGraph(root, progressGraph(s)));
    assert.match(readFileSync(join(root,"replay.svg"), "utf8"), /0 \/ 6 files/);
    m.checked(tasks[0]);
    assert.match(readFileSync(join(root,"replay.svg"), "utf8"), /3 \/ 6 files/);
    assert.deepEqual(readdirSync(root), ["replay.svg"]);
  } finally { rmSync(root, { recursive: true, force: true }); }
});

const report = {
  workers: 2, summary: { revision: "1234567890abcdef" }, observations: 40, totalMs: 8000, engineMs: 1010,
  replayMs: 17000, differences: { replayMs: 3000 }, kernelOnly: { replayMs: 1000 },
  profiles: { fast: { files: 12, replayMs: 5000 }, "slow&<script>": { files: 9, replayMs: 12000 } },
  timingsMs: { "0/warmup": 7000, "1/missing-batch-1": 1200,
    ...Object.fromEntries(Array.from({length:20}, (_,i) => [i%2 + "/batch-" + i, (20-i)*100])) },
};

test("time percentiles use nearest ranks across workers and include the held batches", () => {
  assert.deepEqual(timingStats(report), {
    batches: 20, sum: 21000, median: 1000, p95: 1900, longest: 2000, throughput: 5,
  });
  const graph = performanceGraph(report);
  assert.match(graph, /P95  1\.9 s/);
  assert.ok(graph.includes("slow&amp;&lt;script&gt;"));
  assert.ok(graph.indexOf("slow&amp;") < graph.indexOf(">fast<"));
  assert.doesNotMatch(graph, /Infinity|NaN|<script>/);
  assert.throws(() => timingStats({ ...report, replayMs: report.replayMs+1 }));
  assert.throws(() => timingStats({ ...report, timingsMs: {} }));
  assert.doesNotMatch(performanceGraph({ ...report, totalMs: 0 }), /Infinity|NaN/);
});

test("GNU and macOS time normalize to milliseconds and bytes", () => {
  const value = { rssBytes: 512 * 1024, userMs: 1500, systemMs: 30 };
  const raw = "real 15.00\nuser 1.50\nsys 0.03\n   524288  maximum resident set size\n     999  page faults\n";
  assert.deepEqual(parseUsage("darwin", raw), value);
  assert.deepEqual(parseUsage("linux", "rss 512\nuser 1,50\nsys 0.03\n"), value);
  for (const text of ["", raw + raw, raw.replace("1.50","-1.50"), raw.replace("524288","0")]) {
    assert.throws(() => parseUsage("darwin", text));
  }
  assert.throws(() => parseUsage("linux", raw));
});

test("batch memory ranks include held cases and exclude build commands", () => {
  const commands = Object.fromEntries(Object.keys(report.timingsMs).map((k,i) =>
    [k, { rssBytes: (i < 2 ? 30-i : i-1) * 1024 * 1024, userMs: 100, systemMs: 20 }]));
  const run = { ...report, usage: { system: "linux", arch: "x64", commands } };
  assert.deepEqual(timingStats(run).usage, {
    peakRssBytes: 30*1024*1024, command: "0/warmup", maxBatchRssBytes: 20*1024*1024,
    p95BatchRssBytes: 19*1024*1024, batchCpuMs: 2400,
  });
  const image = performanceGraph(run);
  for (const text of ["30 MiB","20 MiB","19 MiB","2.4 s","0/warmup","linux","x64"]) {
    assert.ok(image.includes(text), text);
  }
  assert.doesNotMatch(performanceGraph(report), /Peak RSS/);
  delete commands["0/batch-0"];
  assert.throws(() => timingStats(run));
});
