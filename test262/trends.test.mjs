import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { append, chart, group, latest, render, start, table, validate } from "../scripts/proof-trends.mjs";
import { sha256 } from "./inventory.mjs";
import { graph } from "./graph.mjs";

const load = name => JSON.parse(readFileSync(new URL(name, import.meta.url)));
const history = load("./history.json");
const areas = load("../docs/benchmarks/areas.json");

test("the README retains all milestones and thins only the axis labels", () => {
  const revision = history.revision;
  for (const length of [1, 2, 13, 38, 241]) {
    const points = Array.from({ length }, (_, i) => ({ label: "Step " + i, proved: i }));
    const totals = { files: 300, variants: 600, proved: length - 1, provedVariants: 2 * (length - 1) };
    const svg = graph({ totals, revision, sections: {} }, { points });
    assert.doesNotMatch(svg, /NaN|Infinity/);
    const line = /<polyline [^>]*points="([^"]+)"/.exec(svg)[1].split(" ");
    assert.equal(line.length, length);
    const nodes = [...svg.matchAll(/<circle [^>]*cx="([^"]+)" cy="([^"]+)"[^>]*><title>(.*?)<\/title>/g)];
    assert.equal(nodes.length, length);
    for (const [i, [, x, y, label]] of nodes.entries()) {
      assert.equal(line[i], x + "," + y);
      assert.ok(label.includes("Step " + i + " · " + i + " files"));
    }
    assert.match(svg, />Start<\/text>/);
    if (length > 1) assert.ok(svg.includes(">#" + (length - 1) + "</text>"));
    assert.ok([...svg.matchAll(/>#\d+<\/text>/g)].length <= 13);
  }
});

test("JST day labels preserve both endpoints and every milestone date", () => {
  for (const dates of [
    ["2026-12-27"],
    ["2026-12-27","2026-12-27","2026-12-28","2026-12-30"],
    Array.from({length:241}, (_, i) => new Date(Date.UTC(2026,11,27+i)).toISOString().slice(0,10)),
  ]) {
    const points = dates.map((date, i) => ({ date, label:"Point " + i, proved:i }));
    const totals = { files:300, proved:dates.length - 1, variants:600, provedVariants:2*(dates.length-1) };
    const svg = graph({ totals, revision:history.revision, sections:{} }, { points });
    const labels = [...svg.matchAll(/<text x="([^"]+)"[^>]*>(\d{4}-\d{2}-\d{2})<\/text>/g)];
    assert.ok(svg.includes(">JST</text>"));
    assert.equal(labels[0][2], dates[0]);
    assert.equal(labels.at(-1)[2], dates.at(-1));
    for (let i=1;i<labels.length;i++) assert.ok(+labels[i][1] - +labels[i-1][1] >= 96);
    assert.equal((svg.match(/stroke-dasharray/g) ?? []).length,labels.length-1);
    assert.deepEqual([...svg.matchAll(/<circle [^>]+><title>[^<]*?(\d{4}-\d{2}-\d{2}) JST/g)]
      .map(m=>m[1]),dates);
  }
});

test("the area trends cover the same full history as the README", () => {
  const svg = chart(areas);
  const lines = [...svg.matchAll(/<polyline [^>]*points="([^"]+)"/g)];
  assert.ok(lines.length);
  for (const [, points] of lines) assert.equal(points.split(" ").length, history.points.length);
});

test("the area history and generated files agree with all proof milestones", () => {
  render(areas, history);
  const bad = change => {
    const data = structuredClone(areas);
    change(data);
    assert.throws(() => validate(data, history));
  };
  bad(d => d.revision = "other");
  bad(d => d.points.pop());
  bad(d => d.points.reverse());
  bad(d => d.totals.arrays++);
  bad(d => d.points[0].counts.errors++);
  bad(d => d.points[0].counts.other = -1);
  bad(d => d.points[1].counts.arrays = d.totals.arrays + 1);
  bad(d => d.points[1].counts.extra = 0);
});

test("negative metadata and binding patterns have priority over directory labels", () => {
  const classify = (dir, phase = "positive") => group({ path: "test/" + dir + "/a.js", phase });
  const name = "language/statements/class/dstr";
  for (const phase of ["parse", "resolution", "runtime"]) assert.equal(classify(name, phase), "errors");
  assert.equal(classify(name), "destructuring");
  assert.equal(classify("language/expressions/class"), "classes");
  assert.equal(classify("language/statements/async-generator"), "functions");
  assert.equal(classify("language/module-code"), "modules");
  assert.equal(classify("intl402/Temporal"), "intl402");
  assert.equal(classify("built-ins/Temporal"), "temporal");
  assert.equal(classify("built-ins/TypedArray/prototype/map"), "binary");
  assert.throws(() => classify("new-category"));
  assert.throws(() => classify(name, "unknown"));
});

function fixture() {
  const a = { path: "test/built-ins/Array/a.js", sha256: sha256("a"), phase: "positive",
    modes: ["sloppy", "strict"] };
  const b = { path: "test/language/module-code/b.js", sha256: sha256("b"), phase: "resolution",
    modes: ["module"] };
  const dep = { path: "test/language/module-code/c_FIXTURE.js", sha256: sha256("c") };
  const digest = sha256(JSON.stringify([[a.path, a.sha256, "array", a.modes],
    [b.path, b.sha256, "resolution", b.modes, dep]]));
  const files = new Map([[a.path,a], [b.path,b]]);
  const series = { revision: history.revision, files: 2, points: [history.points[0],
    { digest, label: "Module and array", proved: 2, provedVariants: 3 }] };
  const report = { schema: "js-lean.test262/1", ok: true, observations: 3,
    summary: { revision: series.revision, digest },
    proofs: [{ ...b, profile: "resolution", dependencies: [dep] }, { ...a, profile: "array" }] };
  return { files, series, report: structuredClone(report) };
}

test("derive the latest point from all matching files, independent of worker order", () => {
  const { files, series, report } = fixture();
  const initial = start(files, series);
  const data = latest(files, series, report, initial);
  assert.equal(initial.points.length, 1);
  assert.equal(data.points[1].counts.arrays, 1);
  assert.equal(data.points[1].counts.errors, 1);
  assert.equal(data.points[1].counts.modules, 0);
  report.proofs.reverse();
  assert.deepEqual(latest(files, series, report, data), data);
  assert.throws(() => append(data, files, series, report));
  assert.match(chart(data), /2 \/ 2/);
  assert.doesNotMatch(chart(data), /NaN|Infinity/);
  assert.match(table(data, series), /\| Expected errors \| 1 \| \+1 \| 0 \| 1 \| 100.00% \|/);
  const stale = structuredClone(data);
  stale.totals.arrays = 0;
  assert.throws(() => latest(files, series, report, stale));
});

test("reject stale sources, changed profiles and dependencies, duplicates and missing modes", () => {
  for (const mutate of [
    r => r.ok = false, r => r.observations--, r => r.summary.digest = "wrong",
    r => r.summary.revision = "other", r => r.proofs.pop(), r => r.proofs[0] = r.proofs[1],
    r => r.proofs[0].path += ".missing", r => r.proofs[0].sha256 = sha256("wrong"),
    r => r.proofs[1].modes.pop(), r => r.proofs[0].profile = "array",
    r => r.proofs[0].dependencies[0].sha256 = sha256("other"),
  ]) {
    const { files, series, report } = fixture();
    mutate(report);
    assert.throws(() => latest(files, series, report, start(files, series)));
  }
});
