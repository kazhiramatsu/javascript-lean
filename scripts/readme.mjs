// Check published evidence without rebuilding the proofs or contacting GitHub.
import assert from "node:assert/strict";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../", import.meta.url));
const read = path => readFileSync(resolve(root, path), "utf8");
const readme = read("README.md");
const { totals, phases, composition } = JSON.parse(read("docs/test262/summary.json"));
const count = n => n.toLocaleString("en-US");
const pastParsing = totals.proved - phases.parse.proved;
const fresh = readme
  .replace(/\*\*[\d,]+ of [\d,]+ files\*\*/, () =>
    "**" + count(totals.proved) + " of " + count(totals.files) + " files**")
  .replace(/Of the [\d,]+ credited files past parsing, \*\*[\d,]+\*\*/, () =>
    "Of the " + count(pastParsing) + " credited files past parsing, **" + count(composition.files) + "**");
assert(fresh.includes("**" + count(totals.proved) + " of " + count(totals.files) + " files**"));
assert(fresh.includes("Of the " + count(pastParsing) + " credited files past parsing, **" + count(composition.files) + "**"));
if (process.argv[2] === "--write") writeFileSync(resolve(root, "README.md"), fresh);
else assert(fresh === readme, "Run node scripts/readme.mjs --write after publishing coverage");

const { baseline, flow } = JSON.parse(read("docs/benchmarks/cli.json"));
function percentile(values, q) {
  return values.toSorted((a, b) => a - b)[Math.ceil(q * values.length) - 1];
}
const seconds = ms => (ms / 1000).toFixed(3);
for (const report of baseline.reports) {
  assert(report.ok && report.failures === 0 && report.warmups === 1 && report.samples.length === 20);
  const times = [seconds(report.coldMs) + " s"];
  for (const key of ["verify", "replay"]) {
    const ms = report.samples.map(s => s[key + "Ms"]);
    const [p50Ms, p95Ms] = [percentile(ms, 0.5), percentile(ms, 0.95)];
    assert.deepEqual(report.summary[key], { p50Ms, p95Ms });
    times.push(seconds(p50Ms) + " / " + seconds(p95Ms) + " s");
  }
  assert(fresh.includes("(examples/" + report.run.caseId + ") | " + times.join(" | ") + " |"),
    "Timing mismatch for " + report.run.caseId);
}
const { cases, run, summary } = flow.report;
assert(cases.length > 0 && summary.proved === cases.length && cases.every(c => c.status === "proved"));
const perCase = cases.map(c => c.inputMs + c.proofMs);
const methods = read("docs/benchmarks/cli.md");
for (const time of [run.elapsedMs, run.coldMs, run.elapsedMs - run.coldMs,
    percentile(perCase, 0.5), percentile(perCase, 0.95)]) {
  assert(methods.includes("| " + seconds(time) + " s |"), "Missing Flow time " + time);
}

// The guide moved down one directory. Keep its relative links and existing
// incoming README fragments usable. Only inspect local Markdown links.
const docs = ["README.md", "docs/verification-guide.md", "docs/benchmarks/cli.md", "docs/benchmarks/models.md"];
for (const file of docs) {
  const prose = read(file).replace(/```[^]*?```/g, "");
  for (const [, href] of prose.matchAll(/\]\(([^)\s]+)\)/g)) {
    if (/^https?:/.test(href)) continue;
    const [path, anchor] = href.split("#");
    const target = path ? resolve(root, dirname(file), path) : resolve(root, file);
    assert(existsSync(target), file + " links to missing file " + href);
    if (!anchor || !target.endsWith(".md")) continue;
    const ids = [...read(target).matchAll(/^#{1,6} +(.+)$/gm)].map(([, title]) =>
      title.toLowerCase().replace(/[^\p{L}\p{N}_ -]/gu, "").replaceAll(" ", "-"));
    assert(ids.includes(anchor), file + " links to missing section " + href);
  }
}
console.log("Checked the README, local guide links, proof counts and benchmark percentiles.");
