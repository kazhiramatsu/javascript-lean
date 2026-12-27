// Replay counts and measured times are local to a run. They never
// enter the milestone series or change a file's proof status.
import assert from "node:assert/strict";
import { writeFileSync, mkdirSync, renameSync } from "node:fs";
import { join } from "node:path";
import { format } from "./coverage.mjs";
import { style, xml } from "./graph.mjs";

const lanes = ["review", "differences", "kernelOnly", "diagnostics"];
const labels = ["Candidates for coverage", "Known engine disagreements", "Without an engine result", "Separate diagnostics"];
const duration = ms => {
  if (ms < 100) return ms + " ms";
  const s = Math.round(ms / 1000);
  return s < 60 ? (ms / 1000).toFixed(1) + " s" :
    Math.floor(s / 60) + "m " + String(s % 60).padStart(2, "0") + "s";
};

// Publish a complete file at a time so opening it between batches is safe.
export function writeReplayGraph(folder, body) {
  mkdirSync(folder, { recursive: true });
  const path = join(folder, "replay.svg"), tmp = path + "." + process.pid;
  writeFileSync(tmp, body);
  renameSync(tmp, path);
}

function chart(title, detail, height, description) {
  const svg = [
    `<svg xmlns="http://www.w3.org/2000/svg" width="848" height="${height}" viewBox="0 0 848 ${height}" role="img" aria-labelledby="runTitle runDesc">`,
    "<title id=\"runTitle\">" + xml(title) + "</title>",
    "<desc id=\"runDesc\">" + xml(description) + "</desc>", style,
    '<rect width="100%" height="100%" fill="var(--bg)"/>',
  ];
  const text = (x, y, label, cls = "", anchor = "start") =>
    svg.push(`<text x="${x}" y="${y}" class="${cls}" text-anchor="${anchor}">${xml(label)}</text>`);
  const line = y => svg.push(`<path class="grid" d="M30 ${y} H818"/>`);
  const bar = (x, y, width, n, total, cls = "green") => {
    const w = total ? (width * n / total).toFixed(2) : 0;
    svg.push(`<rect x="${x}" y="${y-11}" width="${width}" height="12" rx="2" class="track"/>`,
      `<rect x="${x}" y="${y-11}" width="${w}" height="12" rx="2" class="${cls}"/>`);
  };
  text(30, 36, title, "heading");
  text(818, 36, detail, "label", "end");
  line(56);
  return { text, line, bar, finish: () => svg.join("\n") + "\n</svg>\n" };
}

// Keep a separate count for disputed files even while the kernel is
// still running. A failed batch cannot advance the counter.
export function meter(tasks, onChange, now = () => performance.now()) {
  const start = now();
  const active = tasks.some(t => t.lane === "diagnostics") ? lanes : lanes.slice(0, 3);
  const data = active.map((lane, i) => ({
    label: labels[i], total: tasks.reduce((n,t) => n + (t.lane === lane ? t.cases.length : 0), 0),
    checked: 0,
  }));
  let completed = 0, last = start;
  const stage = name => {
    last = now();
    onChange({ stage: name, ms: Math.round(last-start), completed, batches: tasks.length,
      lanes: data.map(r => ({ ...r })) });
  };
  function preparing(phase, current, total) {
    assert.equal(completed, 0);
    assert.ok(phase === "modules" || phase === "audits");
    assert.ok(Number.isSafeInteger(current) && current > 0 &&
      Number.isSafeInteger(total) && current <= total);
    if (current === 1 || current === total || current % 16 === 0 || now() - last >= 20000) {
      const label = phase === "modules" ? "Lean modules built" : "Audit files checked";
      stage(label + "  " + format(current) + " / " + format(total));
    }
  }
  function checked(task) {
    assert.equal(tasks[completed], task);
    const entry = data[lanes.indexOf(task.lane)];
    entry.checked += task.cases.length;
    completed++;
    if (completed === tasks.length) stage("Auditing the results");
    else if (completed === 1 || completed % 32 === 0 || now() - last >= 20000) {
      stage("Replaying " + tasks[completed].profile);
    }
  }
  stage("Preparing Lean modules and checking controls");
  return { stage, preparing, checked };
}

export function progressGraph({ stage, ms, completed, batches, lanes }) {
  const n = lanes.reduce((s,r) => s + r.checked, 0);
  const total = lanes.reduce((s,r) => s + r.total, 0);
  const counts = format(n) + " / " + format(total) + " files";
  const height = 229 + lanes.length * 35;
  const { text, line, bar, finish } = chart("Test262 replay", duration(ms) + " elapsed", height,
    stage + ". " + counts + " checked. Coverage is pending.");
  text(30, 89, stage, "heading");
  text(818, 89, format(completed) + " / " + format(batches) + " batches", "label", "end");
  text(30, 133, counts, "number");
  bar(345, 126, 473, n, total, "blue");
  line(155);
  for (const [i, row] of lanes.entries()) {
    const y = 189 + 35 * i;
    text(30, y, row.label);
    bar(308, y, 325, row.checked, row.total, i === 0 ? "green" : "blue");
    text(818, y, format(row.checked) + " / " + format(row.total), "", "end");
  }
  text(30, height - 27, "Batches checked so far. Coverage updates only after all proofs, audits and engine checks pass.", "label");
  return finish();
}

const batchKey = /^\d+\/batch-\d+$/;

function usageStats(report) {
  const { commands } = report.usage;
  const samples = Object.entries(commands);
  assert.deepEqual(Object.keys(commands).sort(), Object.keys(report.timingsMs).sort());
  const batches = samples.filter(([k]) => batchKey.test(k)).map(([,x]) => x);
  const sizes = batches.map(x => x.rssBytes).sort((a,b) => a-b);
  const [command, peak] = samples.reduce((a,b) => b[1].rssBytes > a[1].rssBytes ? b : a);
  // Numbering starts with the review lane. A held batch cannot inherit
  // a matched profile by accident because its offset is out of range.
  const index = batchKey.test(command) ? Number(command.split("-")[1]) : -1;
  const profile = report.proofs?.[index]?.profile;
  return { peakRssBytes: peak.rssBytes, command, ...(profile ? { profile } : {}),
    maxBatchRssBytes: sizes.at(-1), p95BatchRssBytes: sizes[Math.ceil(.95*sizes.length)-1],
    batchCpuMs: batches.reduce((n,x) => n + x.userMs + x.systemMs, 0) };
}

export function timingStats(report) {
  // Includes disputed and unobserved files and diagnostic proofs. The cost table below
  // includes only profiles with matched observations.
  const batches = Object.entries(report.timingsMs)
    .filter(([k]) => batchKey.test(k)).map(([,v]) => v).sort((a,b) => a-b);
  assert.ok(batches.length, "no batch measurements");
  const sum = batches.reduce((s,n) => s+n, 0);
  assert.equal(sum, report.replayMs + report.differences.replayMs + report.kernelOnly.replayMs +
    (report.diagnostics?.replayMs ?? 0));
  const quantile = p => batches[Math.ceil(p * batches.length)-1];
  return { batches: batches.length, sum, median: quantile(0.5), p95: quantile(0.95),
    longest: batches.at(-1), throughput: report.totalMs ? 1000 * report.observations / report.totalMs : null,
    ...(report.usage ? { usage: usageStats(report) } : {}) };
}

const mebibytes = bytes => format(Math.ceil(bytes / (1024*1024))) + " MiB";

export function performanceGraph(report) {
  const { batches, sum, median, p95, longest, throughput, usage } = timingStats(report);
  const ranking = Object.entries(report.profiles).sort((a,b) => b[1].replayMs-a[1].replayMs).slice(0,10);
  const offset = usage ? 118 : 0;
  const yEnd = 278 + offset + 33 * ranking.length;
  const { text, line, bar, finish } = chart("Test262 replay complete",
    report.workers + (report.workers === 1 ? " worker" : " workers") + "  ·  " + report.summary.revision.slice(0,10),
    yEnd + 90, format(report.observations) + " matched modes. " + duration(report.totalMs) +
      " elapsed. 95th percentile batch time " + duration(p95) + "." +
      (usage ? " Highest resident set size " + mebibytes(usage.peakRssBytes) + "." : ""));
  const metric = (x,label,value,dy = 0) => {
    text(x, 86 + dy, label, "label");
    text(x, 122 + dy, value, "number");
  };
  metric(30, "Processing time", duration(report.totalMs));
  metric(232, "Matched modes / s", throughput == null ? "—" : throughput.toFixed(2));
  metric(439, "All batch time", duration(sum));
  metric(646, "Engine checks", duration(report.engineMs));
  text(30, 159, format(batches) + " proof batches");
  text(232, 159, "Median  " + duration(median));
  text(439, 159, "P95  " + duration(p95));
  text(646, 159, "Max  " + duration(longest));
  line(181);
  if (usage) {
    metric(30, "Peak RSS", mebibytes(usage.peakRssBytes), 126);
    metric(232, "Peak batch RSS", mebibytes(usage.maxBatchRssBytes), 126);
    metric(439, "P95 batch RSS", mebibytes(usage.p95BatchRssBytes), 126);
    metric(646, "All batch CPU", duration(usage.batchCpuMs), 126);
    const detail = usage.command + (usage.profile ? "  ·  " + usage.profile : "");
    text(30, 278, "Highest RSS by process   " + detail);
    text(818, 278, report.usage.system + "  ·  " + report.usage.arch, "label", "end");
    line(181+offset);
  }
  text(30, 213+offset, "Most time spent by profile", "heading");
  text(818, 213+offset, "Matched files only", "label", "end");
  text(30, 243+offset, "Profile", "label");
  text(300, 243+offset, "Batch time", "label");
  for (const [x,label] of [[599,"Total"],[704,"Files"],[818,"ms / file"]]) text(x,243+offset,label,"label","end");
  line(253+offset);
  for (const [i,[name,p]] of ranking.entries()) {
    const y = 279 + offset + i*33;
    text(30,y,name);
    bar(300,y,178,p.replayMs,ranking[0][1].replayMs);
    text(599,y,duration(p.replayMs),"","end");
    text(704,y,format(p.files),"","end");
    text(818,y,format(Math.round(p.replayMs/p.files)),"blue","end");
  }
  line(yEnd - 9);
  text(30, yEnd+24, "Processing time includes the controller and the longest worker. Batch time sums across workers.", "label");
  text(30, yEnd+52, "Measurements include process startup and any waiting for a local Lean slot. Queue time on CI is excluded.", "label");
  return finish();
}
