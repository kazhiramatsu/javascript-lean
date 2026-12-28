// Archive one measured CI result without mixing times into proof coverage.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { format } from "../test262/coverage.mjs";
import { style, xml } from "../test262/graph.mjs";
import { project, sha256 } from "../test262/inventory.mjs";
import { timingStats } from "../test262/replay-graph.mjs";

const dir = join(project, "docs/benchmarks");
const json = file => JSON.parse(readFileSync(file, "utf8"));
const series = join(dir, "samples.json");
const history = () => json(join(project, "test262/history.json"));
const repo = "https://github.com/kazhiramatsu/javascript-lean";
const positive = n => Number.isSafeInteger(n) && n > 0;
const rate = s => s.modes * 1000 / s.totalMs;
const peak = s => s.peakRssBytes === null ? "—" : format(Math.ceil(s.peakRssBytes / 1048576));

function duration(ms) {
  const t = Math.round(ms / 1000);
  return Math.floor(t / 60) + ":" + String(t % 60).padStart(2, "0");
}

// Use the same imported Lean modules on every worker as an internal
// reference. Exclude tests, replay batches, controller work and partial builds.
export function workerReference({ workers, workerMs, usage, modules }) {
  if (!(workers > 1) || !usage?.commands || !modules?.length) return;
  const sharedCpuMs = Array(workers).fill(0);
  let sharedModules = 0;
  for (const name of new Set(modules)) {
    const records = sharedCpuMs.map((_, i) => usage.commands[i + "/" + name]);
    if (records.some(r => r === undefined)) continue;
    for (const [i, r] of records.entries()) {
      assert.ok([r.userMs, r.systemMs].every(ms => Number.isSafeInteger(ms) && ms >= 0));
      sharedCpuMs[i] += r.userMs + r.systemMs;
    }
    sharedModules++;
  }
  if (!sharedModules || sharedCpuMs.includes(0)) return;
  return { sharedModules, workerMs, sharedCpuMs };
}

const spread = values => Math.max(...values) / Math.min(...values);
export function spreads({ workerMs, sharedCpuMs }) {
  return [spread(workerMs), spread(sharedCpuMs), spread(workerMs.map((ms,i) => ms / sharedCpuMs[i]))];
}

export function sample(bytes, commit, run, attempt = 1) {
  const r = JSON.parse(bytes), { summary, proofs } = r;
  assert.equal(r.schema, "js-lean.test262/1");
  assert.equal(r.ok, true);
  assert.equal(r.threads, 1);
  const rows = proofs.map(({ path, sha256, profile, modes, dependencies }) =>
    [path, sha256, profile, modes, ...(dependencies ?? [])]);
  assert.equal(sha256(JSON.stringify(rows.sort(([a],[b]) => a < b ? -1 : a > b ? 1 : 0))), summary.digest);
  assert.equal(proofs.length, summary.totals.proved);
  assert.equal(r.observations, summary.totals.provedVariants);
  assert.equal(r.observations, proofs.reduce((n,p) => n + p.modes.length, 0));
  const workers = r.workers ?? 1;
  if (r.jobs !== undefined) assert.ok(positive(r.jobs) && r.jobs <= 4);
  if (r.workers !== undefined) {
    assert.equal(r.workerMs.length, workers);
    assert.equal(r.totalMs, r.controllerMs + Math.max(...r.workerMs));
  }
  // The original serial harness used unprefixed batch names and a
  // separate stopwatch for total replay. Use the individual observations.
  const times = Object.entries(r.timingsMs).filter(([key]) => /^(?:\d+\/)?batch-\d+$/.test(key))
    .map(([,ms]) => ms).sort((a,b) => a-b);
  assert.ok(times.length && times.every(ms => Number.isSafeInteger(ms) && ms >= 0));
  if (r.usage || r.timing) assert.deepEqual(r.timing, timingStats({
    ...r, kernelOnly: r.kernelOnly ?? { replayMs: 0 },
  }));
  const reference = workerReference(r);
  return {
    run, attempt, commit, reportSha256: sha256(bytes),
    revision: summary.revision, digest: summary.digest, lean: r.lean, node: r.node,
    files: proofs.length, modes: r.observations, workers, ...(r.jobs === undefined ? {} : { jobs: r.jobs }), totalMs: r.totalMs,
    engineMs: r.engineMs, batches: times.length,
    medianMs: times[Math.ceil(.5 * times.length) - 1], p95Ms: times[Math.ceil(.95 * times.length) - 1],
    peakRssBytes: r.timing?.usage?.peakRssBytes ?? null,
    ...(reference ? { reference } : {}),
  };
}

export function validate(samples, coverage) {
  assert.ok(samples.length);
  const commits = new Set();
  let last = 0;
  for (const s of samples) {
    assert.match(s.commit, /^[a-f0-9]{40}$/);
    assert.match(s.reportSha256, /^[a-f0-9]{64}$/);
    assert.ok(!commits.has(s.commit) && s.run > last, "duplicate or unordered CI measurement");
    commits.add(s.commit);
    last = s.run;
    assert.equal(s.revision, coverage.revision);
    assert.ok(coverage.points.some(p => s.digest === p.digest && s.files === p.proved &&
      s.modes === p.provedVariants), "no matching coverage milestone");
    assert.ok([s.run,s.attempt,s.workers,s.totalMs,s.files,s.modes,s.batches].every(positive));
    assert.ok([s.engineMs,s.medianMs,s.p95Ms].every(n => Number.isSafeInteger(n) && n >= 0));
    assert.ok(s.engineMs <= s.totalMs && s.medianMs <= s.p95Ms && s.p95Ms <= s.totalMs);
    assert.ok(s.peakRssBytes === null || positive(s.peakRssBytes));
    if (s.jobs !== undefined) assert.ok(positive(s.jobs) && s.jobs <= 4);
    if (s.reference !== undefined) {
      const { sharedModules, workerMs, sharedCpuMs } = s.reference;
      assert.ok(positive(sharedModules) && s.workers > 1);
      for (const values of [workerMs, sharedCpuMs]) {
        assert.ok(Array.isArray(values) && values.length === s.workers && values.every(positive));
      }
      assert.ok(Math.max(...workerMs) <= s.totalMs);
    }
    assert.match(s.lean, /^\d+\.\d+\.\d+$/);
    assert.match(s.node, /^v\d+\.\d+\.\d+$/);
  }
}

export function chart(samples) {
  const rows = samples.slice(-12), refs = rows.filter(s => s.reference);
  const extra = refs.length ? 144 + refs.length * 32 : 0;
  const height = 156 + 36 * rows.length + extra;
  const latest = rows.at(-1), max = Math.max(...rows.map(rate));
  const lines = [
    `<svg xmlns="http://www.w3.org/2000/svg" width="848" height="${height}" viewBox="0 0 848 ${height}" role="img" aria-labelledby="title desc">`,
    "<title id=\"title\">Test262 CI performance</title>",
    "<desc id=\"desc\">" + xml(rows.map(s => s.commit.slice(0,7) + " checked " + s.modes +
      " modes with " + s.workers + " workers and up to " + (s.jobs ?? 1) +
      " Lean processes per worker at " + rate(s).toFixed(2) + " modes per second" +
      (s.reference ? ". Worker elapsed, shared CPU and adjusted ratios were " +
        spreads(s.reference).map(n => n.toFixed(2)).join(", ") : "")).join(". ")) +
      ".</desc>", style, '<rect width="100%" height="100%" fill="var(--bg)"/>',
  ];
  const text = (x, y, value, cls = "", edge = "start") =>
    lines.push(`<text x="${x}" y="${y}" class="${cls}" text-anchor="${edge}">${xml(value)}</text>`);
  const bar = (x,y,w,cls) => lines.push(`<rect x="${x}" y="${y}" width="${w}" height="11" rx="3" class="${cls}"/>`);
  text(26, 34, "Test262 CI performance", "heading");
  text(820, 34, "Suite " + latest.revision.slice(0,9) + " · Lean -j1 per process", "label", "end");
  lines.push('<path d="M26 51 H820" class="grid"/>');
  text(26, 78, "Commit", "label");
  for (const [x, title] of [[165,"Files"],[244,"Modes"],[364,"Workers × jobs"],[637,"Modes / s"],[723,"Time"],[820,"RSS MiB"]]) {
    text(x, 78, title, "label", "end");
  }
  for (const [n,s] of rows.entries()) {
    const y = 112 + n*36, cls = s === latest ? "green" : "blue";
    text(26, y, s.commit.slice(0,7));
    text(165, y, format(s.files), "", "end");
    text(244, y, format(s.modes), "", "end");
    text(364, y, s.workers + " × " + (s.jobs ?? 1), "", "end");
    bar(383, y-11, 177, "track");
    bar(383, y-11, (rate(s)*177/max).toFixed(2), cls);
    text(637, y, rate(s).toFixed(2), cls, "end");
    text(723, y, duration(s.totalMs), "", "end");
    text(820, y, peak(s), "", "end");
  }
  lines.push(`<path d="M26 ${height-extra-53} H820" class="grid"/>`);
  text(26, height-extra-24, "One run per commit. Time is minutes and seconds. A dash means peak RSS was not recorded.", "label");
  if (refs.length) {
    const top = height - extra;
    const ratio = n => n.toFixed(2) + "×";
    const scale = Math.max(2, ...refs.flatMap(s => spreads(s.reference)));
    text(26, top + 22, "Worker variation", "heading");
    text(820, top + 22, "Largest / smallest value across workers", "label", "end");
    lines.push(`<path d="M26 ${top+39} H820" class="grid"/>`);
    text(26, top + 64, "Commit", "label");
    for (const [x, header] of [[174,"Modules"],[282,"Fastest"],[367,"Slowest"],[550,"Elapsed"],[648,"Shared CPU"],[820,"Adjusted"]]) {
      text(x, top + 64, header, "label", "end");
    }
    for (const [n,s] of refs.entries()) {
      const y = top + 96 + n*32, { workerMs, sharedModules } = s.reference;
      const [elapsed, cpu, adjusted] = spreads(s.reference);
      text(26, y, s.commit.slice(0,7));
      text(174, y, format(sharedModules), "", "end");
      text(282, y, duration(Math.min(...workerMs)), "", "end");
      text(367, y, duration(Math.max(...workerMs)), "", "end");
      for (const [x, value, cls] of [[383,elapsed,"blue"],[668,adjusted,"green"]]) {
        bar(x, y-11, 96, "track");
        bar(x, y-11, (96 * (value-1) / (scale-1)).toFixed(2), cls);
      }
      text(550, y, ratio(elapsed), "blue", "end");
      text(648, y, ratio(cpu), "", "end");
      text(820, y, ratio(adjusted), "green", "end");
    }
    text(26, height-24, "Bars start at 1×. Adjusted values divide each worker’s elapsed time by its CPU time on shared modules.", "label");
  }
  return lines.join("\n") + "\n</svg>\n";
}

export function table(samples) {
  const lines = [
    "# Test262 CI performance", "",
    "[Proof coverage](../test262/coverage.md) · [Coverage by area](areas.md) · [Measurements](samples.json) · [How to run the harness](../../test262/README.md)", "",
    "![Throughput, processing time and peak memory by commit](performance.svg)", "",
    "Each row records one successful GitHub Actions replay. The chart shows up to twelve recent measurements. " +
      "Compare the file mix, tool versions, worker count and process limits when interpreting a change in throughput.", "",
    "| Commit | CI run | Files | Modes | Workers | Jobs per worker | Time | Modes/s | Engine | Batches | Median | P95 | Peak RSS |",
    "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
  ];
  const seconds = ms => (ms / 1000).toFixed(2) + " s";
  for (const s of samples) lines.push("| [" + s.commit.slice(0,7) + "](" + repo + "/commit/" + s.commit +
    ") | [" + s.run + "](" + repo + "/actions/runs/" + s.run + "/attempts/" + s.attempt + ") | " +
    [format(s.files),format(s.modes),s.workers,s.jobs ?? 1,duration(s.totalMs),rate(s).toFixed(2),seconds(s.engineMs),
      format(s.batches),seconds(s.medianMs),seconds(s.p95Ms),s.peakRssBytes ? peak(s) + " MiB" : "—"].join(" | ") + " |");
  lines.push("", "## Reading the measurements", "",
    "- Files and modes count only proofs with matching engine results. Modes/s divides those modes by processing time.",
    "- Workers run on separate machines. Jobs per worker is the maximum number of concurrent Lean processes on one machine. Each process runs with `-j1`. Earlier reports used one process per worker.",
    "- For a single serial process, time covers the entire harness. Distributed runs add controller time to the longest worker time. This excludes CI queues, artifact transfers and tool installation.",
    "- Worker variation compares the largest and smallest readings within a run. Elapsed time excludes the controller. Shared CPU sums user and system time for the same set of Lean modules built on every worker. The chart omits runs without this reference.",
    "- The adjusted ratio uses each worker’s elapsed time divided by its own shared CPU time before comparing the largest and smallest values. It estimates how much variation remains after accounting for runner speed. Module mix, parallelism and contention can still affect it. The two extremes can come from different workers in each column.",
    "- Engine time covers the controller’s engine checks. Batch quantiles use the nearest rank over all measured Lean replay batches, including held files. Batch sizes and proof obligations vary.",
    "- Peak RSS is the largest resident set of one measured process. A dash denotes an unavailable sample. Peak RSS does not measure the combined memory of overlapping jobs.",
    "- The samples retain the report hash, coverage digest, upstream revision and tool versions. They are historical measurements. Coverage is recomputed independently on every run.", "",
    "## Recording a sample", "",
    "Download the successful run’s Test262 artifact. Check the head commit, run ID and attempt on GitHub, then run these commands from the repository root.", "",
    "```sh", "npm ci --prefix test262 --ignore-scripts --no-fund --no-audit",
    'node scripts/ci-performance.mjs --record "$RUN_ID" "$COMMIT" "$REPORT_DIR/proofs.json" "$ATTEMPT"',
    "node scripts/ci-performance.mjs", "```", "");
  return lines.join("\n");
}

export function render(samples, record = false) {
  validate(samples, history());
  for (const [file, text] of [
    [series, JSON.stringify(samples, null, 2) + "\n"],
    [join(dir,"performance.svg"), chart(samples)],
    [join(dir,"README.md"), table(samples)],
  ]) {
    if (record) writeFileSync(file, text);
    else assert.equal(readFileSync(file, "utf8"), text, "stale performance record " + file);
  }
}

if (import.meta.main) {
  const samples = json(series);
  const args = process.argv.slice(2);
  if (args.length === 0) render(samples);
  else {
    assert.ok(args[0] === "--record" && (args.length === 4 || args.length === 5),
      "usage: node scripts/ci-performance.mjs [--record RUN COMMIT REPORT [ATTEMPT]]");
    const [,run,commit,report,attempt="1"] = args;
    samples.push(sample(readFileSync(report),commit,Number(run),Number(attempt)));
    render(samples,true);
  }
}
