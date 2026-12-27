// Classify the pinned corpus once per replay. A proof can contribute to
// exactly one group, irrespective of its profile or number of modes.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import { inventory, project, sha256 } from "../test262/inventory.mjs";
import { format } from "../test262/coverage.mjs";
import { style, xml } from "../test262/graph.mjs";

const folder = join(project, "docs/benchmarks");
const read = file => JSON.parse(readFileSync(file, "utf8"));
const series = () => read(join(project, "test262/history.json"));
const file = join(folder, "areas.json");
const names = {
  errors: "Expected errors",
  destructuring: "Destructuring",
  classes: "Class syntax",
  functions: "Function syntax",
  expressions: "Other expressions",
  statements: "Other statements",
  modules: "Modules and imports",
  language: "Other language",
  objects: "Object and Reflect",
  proxy: "Proxy",
  arrays: "Array",
  binary: "Buffers and typed data",
  strings: "String",
  regexp: "RegExp",
  promise: "Promise",
  iterator: "Iterators",
  collections: "Map and Set families",
  temporal: "Temporal",
  date: "Date",
  numeric: "Number, BigInt and Math",
  other: "Other built-ins",
  intl402: "Internationalization",
  annexB: "Annex B",
  staging: "Staging and harness",
};
const keys = Object.keys(names);
const empty = () => Object.fromEntries(keys.map(k => [k, 0]));
const sum = counts => keys.reduce((n, k) => n + counts[k], 0);
const share = (count, total) => total ? (100 * count / total).toFixed(2) + "%" : "—";
const change = n => n > 0 ? "+" + format(n) : format(n);

export function group({ path, phase }) {
  const [root, section, area, form] = path.split("/");
  assert.equal(root, "test");
  if (phase !== "positive") {
    assert.ok(["runtime", "parse", "resolution"].includes(phase), phase);
    return "errors";
  }
  if (section === "language") {
    if (area === "destructuring" || path.includes("/dstr/")) return "destructuring";
    if (["expressions", "statements"].includes(area)) {
      if (form === "class") return "classes";
      if (["function", "arrow-function", "async-arrow-function",
          "async-function", "generators", "async-generator"].includes(form)) {
        return "functions";
      }
      return area;
    }
    if (["arguments-object", "rest-parameters", "function-code"].includes(area)) return "functions";
    if (["module-code", "import", "export"].includes(area)) return "modules";
    return "language";
  }
  if (section === "built-ins") {
    if (area === "Object" || area === "Reflect") return "objects";
    if (area === "Proxy") return "proxy";
    if (area === "Array") return "arrays";
    if (["ArrayBuffer", "SharedArrayBuffer", "TypedArray", "TypedArrayConstructors", "Uint8Array",
        "DataView", "Atomics"].includes(area)) return "binary";
    if (area === "String") return "strings";
    if (area === "RegExp") return "regexp";
    if (area === "Promise") return "promise";
    if (area === "Iterator" || area.endsWith("IteratorPrototype")) return "iterator";
    if (["Set", "Map", "WeakSet", "WeakMap"].includes(area)) return "collections";
    if (area === "Temporal") return "temporal";
    if (area === "Date") return "date";
    if (["Math", "BigInt", "Number"].includes(area)) return "numeric";
    return "other";
  }
  if (section === "intl402" || section === "annexB") return section;
  assert.ok(section === "staging" || section === "harness", path);
  return "staging";
}

export function start(files, history) {
  assert.equal(files.size, history.files);
  const totals = empty();
  for (const row of files.values()) totals[group(row)]++;
  assert.equal(history.points[0].proved, 0);
  return { revision: history.revision, totals,
    points: [{ digest: history.points[0].digest, counts: empty() }] };
}

// Use only confirmed proofs. Verify their identity, input hashes, modes
// and order-independent coverage digest before deriving any counts.
export function append(data, files, history, report) {
  assert.equal(report.schema, "js-lean.test262/1");
  assert.equal(report.ok, true);
  assert.equal(report.summary.revision, history.revision);
  assert.equal(data.revision, history.revision);
  const point = history.points[data.points.length];
  assert.ok(point, "no matching milestone");
  assert.equal(report.summary.digest, point.digest);
  assert.equal(report.proofs.length, point.proved);
  assert.equal(report.observations, point.provedVariants);
  const counts = empty(), seen = new Set();
  let modes = 0;
  const rows = report.proofs.map(proof => {
    const row = files.get(proof.path);
    assert.ok(row && !seen.has(row.path), proof.path);
    seen.add(row.path);
    assert.equal(proof.sha256, row.sha256, row.path);
    assert.deepEqual(proof.modes, row.modes, row.path);
    modes += row.modes.length;
    counts[group(row)]++;
    return [row.path, row.sha256, proof.profile, row.modes, ...(proof.dependencies ?? [])];
  });
  assert.equal(modes, point.provedVariants);
  rows.sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0);
  assert.equal(sha256(JSON.stringify(rows)), point.digest);
  data.points.push({ digest: point.digest, counts });
}

export function validate(data, history) {
  assert.equal(data.revision, history.revision);
  assert.deepEqual(Object.keys(data.totals), keys);
  for (const total of Object.values(data.totals)) assert.ok(Number.isSafeInteger(total) && total >= 0);
  assert.equal(sum(data.totals), history.files);
  assert.ok(data.points.length > 1 && data.points.length === history.points.length);
  for (const [i, { digest, counts }] of data.points.entries()) {
    assert.equal(history.points[i].digest, digest);
    assert.deepEqual(Object.keys(counts), keys);
    for (const k of keys) assert.ok(Number.isSafeInteger(counts[k]) &&
      counts[k] >= 0 && counts[k] <= data.totals[k], k);
    assert.equal(sum(counts), history.points[i].proved);
  }
}

function rows(data) {
  const last = data.points.at(-1).counts, previous = data.points.at(-2).counts;
  return keys.map(key => ({
    name: names[key], values: data.points.map(p => p.counts[key]), total: data.totals[key],
    proved: last[key], remaining: data.totals[key] - last[key], gain: last[key] - previous[key],
  }));
}

// The small multiples share the same milestone axis. Their vertical scale
// fits each area's history. Only the horizontal bars compare percentages.
export function chart(data) {
  const count = sum(data.points.at(-1).counts), total = sum(data.totals);
  const start = Math.max(0, data.points.length - 12);
  const latest = data.points.length - 1;
  const gained = count - sum(data.points.at(-2).counts);
  const height = keys.length * 36 + 258;
  const line = y => '<path d="M26 ' + y + 'H948" class="grid" fill="none"/>';
  const text = (x, y, label, cls = "", align = "start") =>
    '<text x="' + x + '" y="' + y + '" class="' + cls + '" text-anchor="' + align + '">' +
    xml(label) + '</text>';
  const svg = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="974" height="' + height +
      '" viewBox="0 0 974 ' + height + '" role="img" aria-labelledby="title desc">',
    '<title id="title">Test262 coverage by area</title>',
    '<desc id="desc">Confirmed by Lean and Node.js for all required modes. Each file belongs to one area. ' +
      'Change is the difference from the previous milestone. The linked table gives exact counts.</desc>',
    style, '<rect width="100%" height="100%" fill="var(--bg)"/>',
    text(26, 36, "Test262 coverage by area", "heading"),
    text(948, 36, "Milestone #" + latest + "   ·   tc39/test262 " + data.revision.slice(0,10), "label", "end"),
    text(26, 73, format(count) + " / " + format(total), "number"),
    text(308, 73, share(count, total), "number green"),
    text(540, 73, change(gained) + " since #" + (latest-1), "heading blue"),
    text(948, 73, format(total - count) + " left", "heading", "end"),
    text(26, 103, "A match requires a Lean proof and the expected Node.js result in every required mode.", "label"),
    text(26, 126, "Each trend line uses its own scale. The bars share a scale from 0% to 100%.", "label"),
    line(143),
    text(26, 168, "Area", "label"),
    text(293, 168, "Trend  #" + start + "–" + latest, "label", "middle"),
    text(394, 168, "Share matched", "label"),
    ...["Matched", "Change", "Left", "Total"].map((s, i) =>
      text([695, 780, 865, 948][i], 168, s, "label", "end")),
    line(181),
  ];
  let y = 207;
  for (const [i, row] of rows(data).entries()) {
    const { name, values, proved, remaining, total, gain } = row;
    if ([1, 8, 21].includes(i)) {
      svg.push(line(y - 19));
      y += 8;
    }
    const sample = values.slice(start);
    const peak = Math.max(1, ...sample);
    const points = sample.map((value, j) => [
      Math.round(225 + 136 * j / (sample.length - 1)), Math.round(y + 3 - 20 * value / peak),
    ]);
    svg.push('<g>', '<title>' + xml(name + " · " + sample.map(format).join(" → ")) + '</title>',
      text(26, y, name),
      '<path d="M225 ' + (y+3) + 'H361" class="grid" fill="none"/>');
    if (sample.some(Boolean)) {
      const [x0, y0] = points.at(-1);
      svg.push('<polyline fill="none" stroke="var(--blue)" stroke-width="1.9" points="' +
        points.map(p => p.join(",")).join(" ") + '"/>',
        '<circle cx="' + x0 + '" cy="' + y0 + '" r="3" fill="var(--blue)"/>');
    }
    const width = total ? (proved / total * 133).toFixed(3) : 0;
    svg.push('<rect x="394" y="' + (y-11) + '" width="133" height="11" rx="2" class="track"/>',
      '<rect x="394" y="' + (y-11) + '" width="' + width + '" height="11" rx="1" fill="var(--green)"/>',
      text(601, y, share(proved, total), proved ? "green" : "label", "end"),
      text(695, y, format(proved), "", "end"), text(780, y, change(gain), gain ? "blue" : "label", "end"),
      text(865, y, format(remaining), "", "end"), text(948, y, format(total), "label", "end"), '</g>');
    y += 36;
  }
  svg.push(line(y - 17), text(26, y + 9,
    "Expected errors are grouped first. Other rows contain only positive tests. File counts never overlap.", "label"),
    '</svg>', '');
  return svg.join("\n");
}

export function table(data, history) {
  const last = data.points.length - 1;
  const items = rows(data);
  const trend = data.points.map((_, i) => "#" + i).join(" | ");
  const lines = [
    "# Test262 coverage by area", "",
    "[All proof results](../test262/coverage.md) · [Source counts](areas.json) · [CI performance](README.md)", "",
    "![Matched files, change and remaining work by area](areas.svg)", "",
    "## Latest changes", "",
    "At milestone #" + last + " (" + history.points[last].label + "), **" +
      format(history.points[last].proved) + " of " + format(history.files) +
      " files** matched in all required modes. Change is the difference from #" + (last - 1) +
      ". Files left include engine differences, missing diagnostics and cases without a proof.", "",
    "| Area | Matched | Change | Left | Total | Share |",
    "| --- | ---: | ---: | ---: | ---: | ---: |",
    ...items.map(r => "| " + [r.name, format(r.proved), change(r.gain), format(r.remaining), format(r.total),
      share(r.proved, r.total)].join(" | ") + " |"),
    "", "## Matched files by milestone", "",
    "The horizontal axis advances by milestone. The time between milestones varies. A shared semantic rule can cover thousands of related inputs at once, so the rate can change sharply.", "",
    "| Area | " + trend + " |", "| --- |" + " ---: |".repeat(data.points.length),
    ...items.map(r => "| " + r.name + " | " + r.values.map(format).join(" | ") + " |"),
    "| **All areas** | " + data.points.map(p => format(sum(p.counts))).join(" | ") + " |",
    "", ...data.points.map((_, i) => "- #" + i + " " + history.points[i].label),
    "", "## How files are grouped", "",
    "Each [pinned file](https://github.com/tc39/test262/tree/" + data.revision + "/test) appears once. The [classification rules](../../scripts/proof-trends.mjs) use Test262 metadata and paths. A file may exercise several features. Its group describes its test directory.", "",
    "- Expected errors include parse, module resolution and runtime errors from every directory.",
    "- Within positive language tests, destructuring directories take priority over classes, functions, statements and expressions. Modules and imports cover the module-code, import and export directories.",
    "- Built-in groups use the top-level object directory. Buffers and typed data include Atomics and DataView. Internationalization includes its own Temporal tests.",
    "- A file counts only when its source and all required modes match the pinned inventory and the proof report matches the [milestone digest](../../test262/history.json).",
    "", "## Reproduction", "",
    "Run `node scripts/proof-trends.mjs` to verify the committed chart and tables offline. A [full replay](../../test262/README.md) recomputes the latest point against the pinned corpus. Recording a new milestone extends this series. Use `node scripts/proof-trends.mjs --record artifacts/test262/proofs.json` to add a missing last point from its saved report, or supply reports in milestone order with `--rebuild` to recreate the series.", "",
  ];
  return lines.join("\n");
}

// Recompute the latest point from a fresh worker collection or local
// replay. Offline checks alone cannot rediscover the area of each source.
export function latest(files, history, report, saved = read(file)) {
  assert.equal(saved.revision, history.revision);
  assert.deepEqual(saved.totals, start(files, history).totals);
  const length = history.points.length;
  assert.ok(saved.points.length === length || saved.points.length === length - 1);
  const data = { ...saved, points: saved.points.slice(0, length - 1) };
  append(data, files, history, report);
  validate(data, history);
  return data;
}

export function render(data, history, write = false, proposal) {
  validate(data, history);
  for (const [path, content] of [
    [file, JSON.stringify(data, null, 2) + "\n"],
    [join(folder, "areas.svg"), chart(data)],
    [join(folder, "areas.md"), table(data, history)],
  ]) {
    if (proposal) writeFileSync(join(proposal, "docs/benchmarks", basename(path)), content);
    else if (write) writeFileSync(path, content);
    else assert.equal(readFileSync(path, "utf8"), content, "outdated area chart " + path);
  }
}

if (import.meta.main) {
  const history = series();
  const [method, ...reports] = process.argv.slice(2);
  if (!method) render(read(file), history);
  else {
    assert.ok(["--record", "--rebuild"].includes(method) && reports.length,
      "usage: node scripts/proof-trends.mjs [--record|--rebuild REPORT ...]");
    const { files } = inventory();
    const verified = start(files, history);
    const data = method === "--rebuild" ? verified : read(file);
    assert.deepEqual(data.totals, verified.totals);
    for (const report of reports) append(data, files, history, read(report));
    assert.equal(data.points.length, history.points.length);
    render(data, history, true);
  }
}
