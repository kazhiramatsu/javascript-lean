import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { chart, render, sample, spreads, table, validate, workerReference } from "../scripts/ci-performance.mjs";
import { sha256 } from "./inventory.mjs";

const load = name => JSON.parse(readFileSync(new URL(name, import.meta.url)));
const points = load("../docs/benchmarks/samples.json");
const history = load("./history.json");

test("committed CI measurements match the proof series, chart and table", () => {
  render(points);
  const [one] = points;
  for (const invalid of [{ p95Ms: -1 }, { medianMs: one.p95Ms+1 }, { peakRssBytes: 0 },
    { workers: 0 }, { jobs: 0 }, { jobs: 5 }, { jobs: "4" }, { totalMs: 0 }, { revision: "other" }, { modes: one.modes+1 },
    { digest: "0".repeat(64) }, { run: 0 }, { commit: "<script>" }]) {
    assert.throws(() => validate([{ ...one, ...invalid }], history));
  }
  assert.throws(() => validate([...points,one], history));
  assert.throws(() => validate(points.toReversed(), history));
});

test("the chart and table preserve every performance measurement", () => {
  const fifteen = Array.from({ length: 15 }, (_, i) => ({
    ...points[0], commit: String(i+1).padStart(7,"0") + "a".repeat(33),
    workers: 2, jobs: 4, totalMs: 5000, modes: 50, peakRssBytes: i ? 1048577 : null,
  }));
  const svg = chart(fifteen), md = table(fifteen);
  for (const point of fifteen) {
    assert.ok(svg.includes(">" + point.commit.slice(0,7) + "</text>"));
    assert.ok(md.includes(point.commit));
  }
  assert.match(svg, /10\.00 modes per second/);
  assert.match(svg, /2 × 4/);
  assert.match(md, /Jobs per worker/);
  assert.match(md, /0000001/);
  assert.match(md, /—/);
  assert.match(md, /2 MiB/);
});

test("a sample checks coverage inputs and the longest worker before archiving timings", () => {
  const proofs = [{ path: "test/a.js", profile: "positive", modes: ["strict"], sha256: "a".repeat(64) }];
  const digest = sha256(JSON.stringify(proofs.map(p => [p.path,p.sha256,p.profile,p.modes])));
  const report = {
    ok: true, schema: "js-lean.test262/1", threads: 1, proofs, observations: 1,
    summary: { digest, revision: history.revision, totals: { proved: 1, provedVariants: 1 } },
    workers: 2, workerMs: [100,140], controllerMs: 30, totalMs: 170,
    timingsMs: { "1/batch-5": 73, "0/batch-0": 51, "0/other": 100 },
  };
  const archive = changes => sample(Buffer.from(JSON.stringify({ ...report, ...changes })), "a".repeat(40), 1);
  const measured = archive({});
  assert.equal(measured.medianMs, 51);
  assert.equal(measured.p95Ms, 73);
  assert.equal(measured.peakRssBytes, null);
  assert.equal(archive({ jobs: 4 }).jobs, 4);
  assert.throws(() => archive({ jobs: 5 }));
  for (const invalid of [{ ok: false }, { threads: 2 }, { totalMs: 270 },
    { workerMs: [140] }, { observations: 0 }, { timingsMs: {} },
    { proofs: [{ ...proofs[0], profile: "changed" }] }]) {
    assert.throws(() => archive(invalid));
  }
});

test("worker comparison uses the intersection of module builds and pairs timings by worker", () => {
  const report = {
    workers: 3, workerMs: [100,120,200], modules: ["A","B","A","C"],
    usage: { commands: Object.fromEntries([
      ["2/B",40],["1/B",15],["0/B",10],["0/A",10],["2/A",40],["1/A",15],
      ["0/C",500],["1/C",500],["2/batch-1",200],["0/version",20],
    ].map(([k,ms]) => [k, { userMs: ms-5, systemMs: 5 }])) },
  };
  const ref = workerReference(report);
  assert.deepEqual(ref, { sharedModules: 2, workerMs: [100,120,200], sharedCpuMs: [20,30,80] });
  assert.deepEqual(spreads(ref), [2,4,2]);
  assert.equal(workerReference({ ...report, modules: ["C"] }), undefined);
  assert.equal(workerReference({ ...report, workers: 1 }), undefined);
  const point = { ...points[0], workers: 3, reference: ref };
  assert.match(chart([point]), /Worker variation/);
  validate([point], history);
  for (const changes of [{ sharedModules: 0 }, { workerMs: [1,2] }, { sharedCpuMs: [1,0,1] },
    { workerMs: [1,2,point.totalMs+1] }]) {
    assert.throws(() => validate([{ ...point, reference: { ...ref, ...changes } }], history));
  }
  report.usage.commands["2/A"].systemMs = -1;
  assert.throws(() => workerReference(report));
});
