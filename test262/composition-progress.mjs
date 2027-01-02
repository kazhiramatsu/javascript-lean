// The same Test262 digest can acquire many additional Flow derivations.
import assert from "node:assert/strict";
import { checkDate, format } from "./coverage.mjs";
import { style, xml } from "./graph.mjs";

function countPair(files, variants) {
  assert.ok(Number.isSafeInteger(files) && files >= 0, "invalid file count");
  assert.ok(Number.isSafeInteger(variants) && variants >= files && variants <= 2 * files,
    "invalid variant count");
}

function validate(point, prior) {
  const { date, files, variants, eligibleFiles, eligibleVariants, profiles } = point;
  checkDate(date, prior);
  countPair(files, variants);
  countPair(eligibleFiles, eligibleVariants);
  // Every remaining file must still have one or two required modes.
  countPair(eligibleFiles - files, eligibleVariants - variants);
  assert.ok(Number.isSafeInteger(profiles) && profiles >= 0 && (profiles || !files),
    "invalid profile count");
  if (point.registry !== undefined) assert.match(point.registry, /^[a-f\d]{40}$/);
}

export function compositionHistory(previous, summary, record, now = Date.now()) {
  const { revision, totals, phases, composition } = summary;
  assert.equal(previous.revision, revision, "new Test262 revision needs a new Flow history");
  const points = previous.points.slice();
  assert.ok(points.length && points[0].files === 0 && points[0].eligibleFiles === 0,
    "missing initial baseline");
  for (const [i, point] of points.entries()) validate(point, points[i - 1]?.date);
  const { files, variants, profiles } = composition;
  const counts = {
    files, variants,
    eligibleFiles: totals.proved - phases.parse.proved,
    eligibleVariants: totals.provedVariants - phases.parse.provedVariants,
    profiles: Object.keys(profiles).length,
  };
  const last = points.at(-1);
  if (!Object.entries(counts).every(([key, value]) => last[key] === value)) {
    assert.ok(record, "Flow counts changed, record a new milestone with --record");
    const date = new Date(now + 9 * 3600000).toISOString().slice(0, 10);
    const point = { date, ...counts };
    validate(point, last.date);
    points.push(point);
  }
  return { revision, points };
}

export function compositionGraph({ points }) {
  const last = points.at(-1);
  const { files, variants, eligibleFiles, eligibleVariants } = last;
  const share = eligibleFiles ? (100 * files / eligibleFiles).toFixed(2) + "%" : "–";
  const left = 94, right = 810, top = 117, bottom = 240;
  const limit = Math.max(1, ...points.map(p => p.eligibleFiles));
  const x = i => Math.round((left + (right - left) * i / Math.max(1, points.length - 1)) * 100) / 100;
  const y = n => Math.round((bottom - (bottom - top) * n / limit) * 100) / 100;
  const svg = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="848" height="309" viewBox="0 0 848 309" role="img" aria-labelledby="title desc">',
    '<title id="title">Test262 files with a second proof on the Flow machine</title>',
    `<desc id="desc">From ${xml(points[0].date)} to ${xml(last.date)} JST. Lean checked both derivations for ${files} of ${eligibleFiles} proved files after parsing, covering ${variants} of ${eligibleVariants} mode variants. All ${points.length} milestones appear in order.</desc>`,
    style,
    '<rect width="100%" height="100%" fill="var(--bg)"/>',
    '<text x="25" y="31" class="heading">Test262 · Composed executions</text>',
    `<text x="25" y="71" class="green number">${format(files)} / ${format(eligibleFiles)}</text>`,
    `<text x="25" y="93" class="label">proved files after parsing (${share})</text>`,
    `<text x="354" y="71" class="number">${format(variants)} / ${format(eligibleVariants)}</text>`,
    '<text x="354" y="93" class="label">required mode variants</text>',
    `<text x="650" y="71" class="number">${format(eligibleFiles - files)}</text>`,
    '<text x="650" y="93" class="label">files awaiting Flow</text>',
  ];
  for (const n of new Set([0, Math.round(limit / 2), limit])) {
    svg.push(`<path d="M${left} ${y(n)}H${right}" class="grid"/>`,
      `<text x="${left - 12}" y="${y(n) + 5}" class="label" text-anchor="end">${format(n)}</text>`);
  }
  let printed = left;
  const line = [];
  for (const [i, p] of points.entries()) {
    const a = x(i), b = y(p.files);
    if (i && p.date !== points[i - 1].date && a - printed >= 108 && right - a >= 108) {
      svg.push(`<path d="M${a} ${top}V${bottom}" class="grid" stroke-dasharray="3 4"/>`,
        `<text x="${a}" y="263" text-anchor="middle" class="label">${xml(p.date.slice(5))}</text>`);
      printed = a;
    }
    line.push(a + "," + b);
  }
  svg.push(`<polyline points="${line.join(" ")}" fill="none" stroke="var(--green)" stroke-width="2.5" stroke-linejoin="round"/>`);
  for (const [i, p] of points.entries()) {
    const radius = i === points.length - 1 ? 4 : 2;
    const caption = `#${i} · ${p.date} JST · ${format(p.files)} files · ${format(p.variants)} modes` +
      (p.registry ? " · reconstructed from registry" : "");
    svg.push(`<circle cx="${x(i)}" cy="${y(p.files)}" r="${radius}" fill="var(--green)"><title>${xml(caption)}</title></circle>`);
  }
  svg.push(`<text x="${left}" y="263" class="label">${xml(points[0].date)}</text>`,
    `<text x="${right}" y="263" text-anchor="end" class="label">${xml(last.date)}</text>`,
    '<text x="25" y="293" class="label">Files by milestone · equal spacing · JST · excludes parse rejections</text>',
    `<text x="${right}" y="293" text-anchor="end" class="label">${format(last.profiles)} registered profiles</text>`,
    '</svg>');
  return svg.join("\n") + "\n";
}
