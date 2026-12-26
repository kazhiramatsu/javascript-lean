import assert from "node:assert/strict";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { project } from "./inventory.mjs";
import { format, percent } from "./coverage.mjs";
import { graph } from "./graph.mjs";

function table(name, data) {
  const lines = [
    "| " + name + " | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |",
    "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
  ];
  for (const [key, t] of Object.entries(data)) {
    lines.push(`| ${key} | ${format(t.proved)} | ${format(t.remaining)} | ${format(t.files)} | ${percent(t.proved, t.files)} | ${format(t.provedVariants)} | ${format(t.variants)} |`);
  }
  return lines;
}

export function markdown(summary, series, rows) {
  const { totals, revision, fixtures, sections, phases, modes, pending } = summary;
  const upstream = "https://github.com/tc39/test262/";
  const root = upstream + "tree/" + revision + "/test";
  const labels = { positive: "Normal completion", parse: "Syntax or early error", resolution: "Resolution error", runtime: "Runtime exception" };
  const ordered = Object.entries(sections).sort((a, b) => b[1].files - a[1].files);
  const lines = [
    "# Test262 proof coverage", "",
    "![File counts by milestone and section](progress.svg)", "",
    "Lean checked every required mode of **" + format(totals.proved) + " of " + format(totals.files) +
      " files** (" + percent(totals.proved, totals.files) + "). " +
      "The " + format(totals.remaining) + " remaining files include unselected tests and unsupported features.", "",
    "The [pinned suite](" + root + ") includes staging and Intl402. " +
      format(fixtures) + " fixtures are dependencies. Node observations do not earn proof credit. " +
      "See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.", "",
    "## Sections", "",
    ...table("Section", Object.fromEntries(ordered.map(([key, counts]) =>
      ["[" + key + "](" + root + "/" + key + ")", counts]).concat([["**All files**", totals]]))), "",
    "## Expected outcomes", "",
    ...table("Outcome", Object.fromEntries(Object.entries(labels).map(([phase, name]) => [name, phases[phase]]))), "",
    "## Required modes", "",
    "| Mode | Proved | Remaining | Required |", "| --- | ---: | ---: | ---: |",
    ...Object.entries(modes).map(([key, m]) =>
      `| ${key} | ${format(m.proved)} | ${format(m.required - m.proved)} | ${format(m.required)} |`), "",
    "## Pending files", "",
    "The first matching group determines the row. A test can require more than one new feature. " +
      "The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.", "",
    "| Group | Files |", "| --- | ---: |",
    ...Object.entries(pending).sort((a, b) => b[1] - a[1]).map(([key, n]) => "| " + key + " | " + format(n) + " |"), "",
    "## History", "",
    "The graph uses milestone order. The initial point records the empty set before the first Test262 proof at [d968d78](https://github.com/kazhiramatsu/javascript-lean/tree/d968d78f258a9185299d39c8c2e409f7fe196a61). " +
      "Every later point identifies a distinct set of checked paths and modes. The graph shows the latest twelve points.", "",
    "| # | Milestone | Proved files | Proved variants |", "| ---: | --- | ---: | ---: |",
    ...series.points.map((p, i) => `| ${i} | ${p.label} | ${format(p.proved)} | ${format(p.provedVariants)} |`), "",
    "## Proved files", "",
  ];
  for (const [key, count] of ordered) {
    if (!count.proved) continue;
    lines.push("### " + key, "", "| Source | Expected outcome | Modes |", "| --- | --- | --- |");
    for (const r of rows) {
      if (r.section !== key || r.status !== "proved") continue;
      const url = upstream + "blob/" + revision + "/" + r.path.split("/").map(encodeURIComponent).join("/");
      lines.push("| [`" + r.path.slice(6 + key.length).replaceAll("|", "\\|") + "`](" + url +
        ") | " + labels[r.phase] + " | " + r.modes.join(", ") + " |");
    }
    lines.push("");
  }
  return lines.join("\n");
}

export function explorer(template, chart, rows, revision) {
  const files = rows.map(({ path, section, features, status, reason, phase, type, modes }) =>
    ({ path, section, features, status, reason, phase, type, modes }));
  const data = JSON.stringify({ revision, files }).replaceAll("<", "\\u003c");
  return template.replace("<!--graph-->", () => chart).replace("<!--inventory-->", () => data);
}

export function publish({ summary, rows }, series, report, folder, record) {
  const svg = graph(summary, series);
  const doc = markdown(summary, series, rows);
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const tracked = [
    ["test262/history.json", json(series)],
    ["docs/test262/summary.json", json(summary)],
    ["docs/test262/coverage.md", doc],
    ["docs/test262/progress.svg", svg],
  ];
  mkdirSync(folder, { recursive: true });
  const template = readFileSync(join(project, "test262/explorer.html"), "utf8");
  writeFileSync(join(folder, "index.html"), explorer(template, svg, rows, summary.revision));
  writeFileSync(join(folder, "files.json"), JSON.stringify(rows) + "\n");
  writeFileSync(join(folder, "proofs.json"), json(report));
  for (const [file, body] of tracked) {
    const path = join(project, file);
    if (record) writeFileSync(path, body);
    else assert.ok(readFileSync(path, "utf8") === body, "stale generated file " + file);
  }
}
