// Static and dependency-free so GitHub can show the same graph as the CI report.
import assert from "node:assert/strict";
import { format, percent } from "./coverage.mjs";

export const xml = x => String(x).replaceAll("&", "&amp;").replaceAll("<", "&lt;")
  .replaceAll(">", "&gt;").replaceAll('"', "&quot;");

export const style = `<style>
    svg { --bg:#fff; --ink:#172733; --muted:#516470; --line:#dae2e7; --green:#087655; --blue:#205f9e }
    @media(prefers-color-scheme: dark) {
      svg { --bg:#0d1117; --ink:#ecf2f8; --muted:#a9b9ca; --line:#354151; --green:#64d8ad; --blue:#8fc6ff }
    }
    text { fill:var(--ink); font:15px -apple-system,BlinkMacSystemFont,"Segoe UI",Arial,sans-serif; font-variant-numeric:tabular-nums }
    .label { fill:var(--muted); font-size:14px }
    .heading { font-size:18px; font-weight:600 }
    .number { font-size:28px; font-weight:600 }
    .green { fill:var(--green) }
    .blue { fill:var(--blue) }
    .grid { stroke:var(--line) }
    .track { fill:var(--line) }
    </style>`;

export function graph(summary, history) {
  const { totals: t, revision } = summary;
  const sections = Object.entries(summary.sections).sort((a, b) => b[1].files - a[1].files);
  const points = history.points;
  const shift = points[0].date ? 30 : 0;
  const right = 816, height = 412 + shift + sections.length * 34;
  const title = "Test262 proof coverage";
  const svg = [
    `<svg xmlns="http://www.w3.org/2000/svg" width="848" height="${height}" viewBox="0 0 848 ${height}" role="img" aria-labelledby="title desc">`,
    `<title id="title">${title}</title>`,
    `<desc id="desc">Lean proofs cover ${t.proved} of ${t.files} files and ${t.provedVariants} of ${t.variants} required variants. The line includes every milestone from the initial baseline through #${points.length - 1}.${shift ? ` Dates run from ${xml(points[0].date)} to ${xml(points.at(-1).date)} JST.` : ""} Section bars share a count scale.</desc>`,
    style,
    '<rect width="100%" height="100%" fill="var(--bg)"/>',
  ];
  const text = (x, y, s, cls = "", align = "start") =>
    svg.push(`<text x="${x}" y="${y}" class="${cls}" text-anchor="${align}">${xml(s)}</text>`);
  const line = (x1, x2, y) => svg.push(`<path class="grid" d="M${x1} ${y} H${x2}"/>`);
  text(30, 32, title, "heading");
  text(right, 32, "tc39/test262  ·  " + revision.slice(0, 10), "label", "end");
  const metric = (x, name, n, total, color) => {
    text(x, 69, name, "label");
    text(x, 104, format(n) + " / " + format(total), "number");
    text(x + 370, 103, percent(n, total), color, "end");
  };
  metric(30, "Files proved in every required mode", t.proved, t.files, "green");
  metric(446, "Mode variants proved", t.provedVariants, t.variants, "blue");
  line(30, right, 126);
  text(30, 156, "Files proved by milestone", "heading");
  text(right, 156, "Latest  ·  " + points.at(-1).label, "label", "end");
  // Plot every milestone, including the initial baseline. Only thin
  // tick labels so that adding a milestone never hides earlier results.
  const last = points.length - 1;
  const x = i => +(80 + (right - 106) * i / Math.max(1, last)).toFixed(2);
  const y = n => +(320 - n * 130 / Math.max(1, t.files)).toFixed(2);
  for (const tick of new Set([0, Math.round(t.files / 2), t.files])) {
    text(64, y(tick) + 5, format(tick), "label", "end");
    line(78, right, y(tick));
  }
  // Place boundaries halfway between the last point of a day and the
  // first point of the next. Keep both end dates. Every date also
  // appears in the point titles and the complete table below the graph.
  if (shift) {
    const starts = points.flatMap((p, i) => i && p.date === points[i-1].date ? [] : [i]);
    const left = i => i ? (x(i-1) + x(i))/2 : x(0);
    const center = n => {
      const end = n+1 < starts.length ? left(starts[n+1]) : x(last);
      return Math.max(x(0)+39, Math.min(right-45, (left(starts[n])+end)/2));
    };
    const lastDay = starts.length-1;
    let previous = -Infinity;
    text(64, 374, "JST", "label", "end");
    for (const [n, i] of starts.entries()) {
      const mid = center(n);
      if (n && n !== lastDay && (mid-previous < 96 || center(lastDay)-mid < 96)) continue;
      if (n) svg.push(`<path class="grid" stroke-dasharray="3 4" d="M${left(i)} 190 V320"/>`);
      text(mid, 374, points[i].date, "label", "middle");
      previous = mid;
    }
  }
  const coords = points.map((p, i) => x(i) + "," + y(p.proved)).join(" ");
  svg.push(`<polyline fill="none" stroke="var(--green)" stroke-width="2.5" points="${coords}"/>`);
  const scale = 10 ** Math.floor(Math.log10(Math.max(1, last / 12)));
  const stride = [1, 2, 5, 10].map(n => n * scale).find(n => n * 12 >= last);
  for (const [i, p] of points.entries()) {
    const radius = i === last || i === 0 ? 4 : Math.min(3.5, Math.max(1, 200 / last));
    const label = i === 0 ? "Start" : "#" + i;
    const caption = label + (p.date ? " · " + p.date + " JST" : "") + " · " + p.label + " · " + format(p.proved) + " files";
    svg.push(`<circle class="green" cx="${x(i)}" cy="${y(p.proved)}" r="${radius}"><title>${xml(caption)}</title></circle>`);
    if (i === last || i === 0 || (i % stride === 0 && x(last) - x(i) >= 56)) {
      text(x(i), 345, label, "label", "middle");
    }
    if (i === last || (last < 8 && p.proved)) {
      text(x(i), y(p.proved) - 11, format(p.proved), "green", "middle");
    }
  }
  if (shift) svg.push(`<g transform="translate(0 ${shift})">`);
  const max = Math.max(1, ...sections.map(([, a]) => a.proved));
  text(30, 385, "Section", "label");
  text(154, 385, "Proved files (0–" + format(max) + ")", "label");
  for (const [left, name] of [[436, "Proved"], [562, "Remaining"], [682, "Total"], [right, "Coverage"]]) {
    text(left, 385, name, "label", "end");
  }
  line(30, right, 396);
  for (const [i, [name, a]] of sections.entries()) {
    const baseline = 421 + i * 34;
    text(30, baseline, name);
    svg.push(`<rect class="green" x="154" y="${baseline - 11}" width="${(196*a.proved/max).toFixed(2)}" height="11"/>`);
    text(436, baseline, format(a.proved), "green", "end");
    text(562, baseline, format(a.remaining), "", "end");
    text(682, baseline, format(a.files), "", "end");
    text(right, baseline, percent(a.proved, a.files), "", "end");
  }
  if (shift) svg.push("</g>");
  return svg.join("\n") + "\n</svg>\n";
}

export const outcomes = {
  positive: "Normal completion", parse: "Syntax or early error",
  resolution: "Resolution error", runtime: "Runtime exception",
};

export function outcomeGraph(summary, rows) {
  const { phases, revision } = summary;
  const held = {}, missing = {};
  for (const r of rows) {
    if (r.status !== "pending") continue;
    if (r.reason === "Engine disagreement") held[r.phase] = (held[r.phase] ?? 0) + 1;
    if (r.reason === "No engine result") missing[r.phase] = (missing[r.phase] ?? 0) + 1;
  }
  const title = "Proof coverage by expected outcome";
  const desc = Object.entries(outcomes).map(([k, name]) =>
    name + " covers " + format(phases[k].proved) + " of " + format(phases[k].files) +
    " files with " + format(held[k] ?? 0) + " held for engine disagreement and " +
    format(missing[k] ?? 0) + " without an engine result.").join(" ");
  const svg = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="848" height="316" viewBox="0 0 848 316" role="img" aria-labelledby="outcome-title outcome-desc">',
    '<title id="outcome-title">' + title + '</title>',
    '<desc id="outcome-desc">' + desc + '</desc>',
    style, '<rect width="100%" height="100%" fill="var(--bg)"/>',
  ];
  const text = (x, y, s, cls = "", align = "start") =>
    svg.push(`<text x="${x}" y="${y}" class="${cls}" text-anchor="${align}">${xml(s)}</text>`);
  text(30, 32, title, "heading");
  text(816, 32, "tc39/test262  ·  " + revision.slice(0, 10), "label", "end");
  text(30, 69, "Outcome", "label");
  text(184, 69, "Proof coverage", "label");
  for (const [x, name] of [[450, "Match %"], [515, "Match"], [572, "Lean"], [620, "Diff"], [690, "No result"], [757, "No proof"], [816, "Total"]]) {
    text(x, 69, name, "label", "end");
  }
  svg.push('<path class="grid" d="M30 82 H816 M30 256 H816"/>');
  let y = 112;
  for (const [key, name] of Object.entries(outcomes)) {
    const t = phases[key];
    const n = summary.kernel.phases[key].files;
    assert.equal(n, t.proved + (held[key] ?? 0) + (missing[key] ?? 0), "inconsistent proofs for " + key);
    assert.ok(t.proved <= n && n <= t.files);
    const width = value => (t.files ? 177 * value / t.files : 0).toFixed(2);
    text(30, y, name);
    svg.push(`<rect class="track" x="184" y="${y-11}" width="177" height="11"/>`);
    svg.push(`<rect class="blue" x="184" y="${y-11}" width="${width(n)}" height="11"/>`);
    svg.push(`<rect class="green" x="184" y="${y-11}" width="${width(t.proved)}" height="11"/>`);
    text(450, y, t.files ? percent(t.proved, t.files) : "–", "green", "end");
    text(515, y, format(t.proved), "green", "end");
    text(572, y, format(n), "blue", "end");
    text(620, y, format(held[key] ?? 0), "", "end");
    text(690, y, format(missing[key] ?? 0), "", "end");
    text(757, y, format(t.files - n), "", "end");
    text(816, y, format(t.files), "", "end");
    y += 41;
  }
  text(30, 282, "Green shows proofs confirmed by Node.js in every required mode. Blue adds the other Lean proofs.", "label");
  text(30, 303, "Lean = Match + Diff + No result. Pending files include the last two groups and files without a proof.", "label");
  return svg.join("\n") + "\n</svg>\n";
}
