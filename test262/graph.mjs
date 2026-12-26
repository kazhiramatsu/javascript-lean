// Static and dependency-free so GitHub can show the same graph as the CI report.
import { format, percent } from "./coverage.mjs";

const xml = x => String(x).replaceAll("&", "&amp;").replaceAll("<", "&lt;")
  .replaceAll(">", "&gt;").replaceAll('"', "&quot;");

export function graph(summary, history) {
  const { totals: t, revision } = summary;
  const sections = Object.entries(summary.sections).sort((a, b) => b[1].files - a[1].files);
  const right = 816, height = 368 + sections.length * 34;
  const points = history.points;
  const start = Math.max(0, points.length - 12);
  const visible = points.slice(start);
  const title = "Test262 proof coverage";
  const svg = [
    `<svg xmlns="http://www.w3.org/2000/svg" width="848" height="${height}" viewBox="0 0 848 ${height}" role="img" aria-labelledby="title desc">`,
    `<title id="title">${title}</title>`,
    `<desc id="desc">Lean proofs cover ${t.proved} of ${t.files} files and ${t.provedVariants} of ${t.variants} required variants. The line shows completed file counts by milestone. Section bars share a count scale.</desc>`,
    `<style>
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
    </style>`,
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
  const ymax = Math.max(...visible.map(p => p.proved), 2);
  const step = Math.pow(10, Math.floor(Math.log10(ymax / 2)));
  const top = 2 * Math.ceil(ymax / (2 * step)) * step;
  const x = i => Math.round(80 + (right - 106) * i / Math.max(1, visible.length - 1));
  const y = n => Math.round(276 - n * 86 / top);
  for (const tick of [0, top / 2, top]) {
    text(64, y(tick) + 5, format(tick), "label", "end");
    line(78, right, y(tick));
  }
  const coords = visible.map((p, i) => x(i) + "," + y(p.proved)).join(" ");
  svg.push(`<polyline fill="none" stroke="var(--green)" stroke-width="3" points="${coords}"/>`);
  for (const [i, p] of visible.entries()) {
    svg.push(`<circle class="green" cx="${x(i)}" cy="${y(p.proved)}" r="4"><title>${xml(p.label)} · ${p.proved}</title></circle>`);
    text(x(i), 301, i + start === 0 ? "Start" : "#" + (i + start), "label", "middle");
    if (i === visible.length - 1 || (visible.length <= 8 && p.proved)) {
      text(x(i), y(p.proved) - 11, format(p.proved), "green", "middle");
    }
  }
  const max = Math.max(1, ...sections.map(([, a]) => a.proved));
  text(30, 341, "Section", "label");
  text(154, 341, "Proved files (0–" + format(max) + ")", "label");
  for (const [left, name] of [[436, "Proved"], [562, "Remaining"], [682, "Total"], [right, "Coverage"]]) {
    text(left, 341, name, "label", "end");
  }
  line(30, right, 352);
  for (const [i, [name, a]] of sections.entries()) {
    const baseline = 377 + i * 34;
    text(30, baseline, name);
    svg.push(`<rect class="green" x="154" y="${baseline - 11}" width="${(196*a.proved/max).toFixed(2)}" height="11"/>`);
    text(436, baseline, format(a.proved), "green", "end");
    text(562, baseline, format(a.remaining), "", "end");
    text(682, baseline, format(a.files), "", "end");
    text(right, baseline, percent(a.proved, a.files), "", "end");
  }
  return svg.join("\n") + "\n</svg>\n";
}
