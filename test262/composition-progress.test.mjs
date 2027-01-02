import assert from "node:assert/strict";
import { test } from "node:test";
import { compositionHistory, compositionGraph } from "./composition-progress.mjs";

const initial = { revision: "pinned", points: [
  { date: "2026-12-27", files: 0, variants: 0, eligibleFiles: 0, eligibleVariants: 0, profiles: 0 },
] };
const first = {
  revision: "pinned", digest: "same test suite",
  totals: { proved: 16, provedVariants: 28 },
  phases: { parse: { proved: 6, provedVariants: 9 } },
  composition: { files: 3, variants: 5, profiles: { sample: { files: 3, variants: 5 } } },
};
const second = { ...first, composition: { files: 10, variants: 19, profiles: {
  ...first.composition.profiles, next: { files: 7, variants: 14 },
} } };
const at = Date.parse("2027-01-01T14:59:59Z");

test("Flow milestones can advance with the same proof set and exclude parse errors", () => {
  const once = compositionHistory(initial, first, true, at);
  assert.equal(initial.points.length, 1);
  assert.deepEqual(once.points[1], {
    date: "2027-01-01", files: 3, variants: 5, eligibleFiles: 10, eligibleVariants: 19, profiles: 1,
  });
  assert.deepEqual(compositionHistory(once, first, true, at + 1000), once);
  assert.throws(() => compositionHistory(once, second, false), /changed/);
  const twice = compositionHistory(once, second, true, at + 1000);
  assert.equal(twice.points[2].date, "2027-01-02");
  assert.deepEqual(compositionHistory(twice, second, false), twice);
  const svg = compositionGraph(twice);
  assert.equal(svg.match(/<circle /g).length, 3);
  assert.match(svg, /2026-12-27 to 2027-01-02 JST/);
  assert.match(svg, /100\.00%/);
  assert.match(svg, /10 \/ 10/);
  assert.match(svg, /19 \/ 19/);
  assert.doesNotMatch(compositionGraph(initial), /NaN|Infinity/);
});

test("reject impossible counts, stale data and a lost baseline", () => {
  const once = compositionHistory(initial, first, true, at);
  assert.throws(() => compositionHistory({ ...initial, points: [] }, first, true), /baseline/);
  assert.throws(() => compositionHistory({ ...initial, revision: "other" }, first, true), /revision/);
  assert.throws(() => compositionHistory(once, second, true, at - 86400000), /chronological/);
  for (const change of [{ files: 11, variants: 19 }, { files: 2, variants: 5 },
    { files: 3, variants: 3 }, { date: "2027-02-29" }, { profiles: -1 }, { registry: "bad" }]) {
    const altered = { ...once, points: [once.points[0], { ...once.points[1], ...change }] };
    assert.throws(() => compositionHistory(altered, second, true, at));
  }
  const wrong = { ...second, composition: { ...second.composition, variants: 18 } };
  assert.throws(() => compositionHistory(once, wrong, true, at), /variant count/);
});
