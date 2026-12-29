import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { liveReplay, overlapReplay } from "./live-replay.mjs";

const template = readFileSync(new URL("ModuleLive.lean", import.meta.url), "utf8");

test("a staged graph binds the entry and every dependency to its own file", () => {
  for (const n of [1, 2, 6]) {
    const input = liveReplay(template.replaceAll("Case0", "Case47"), "Case47", n);
    assert.doesNotMatch(input, /READERS|REST|UNITS|STEPS|Case0/);
    assert.equal(input.match(/by kernel_rfl/g).length, n + 2);
    assert.equal(input.match(/ModuleLive\.prepend_parse/g).length, n);
    assert.match(input, /liveUnit% "Case47\.0\.name" "Case47\.raw"/);
    for (let i = 1; i < n; i++) {
      assert.ok(input.includes('liveUnit% "Case47.' + i + '.name" "Case47.' + i + '.raw"'));
      assert.ok(input.includes("ModuleLive.Parse.one input" + i + " = some tree" + i));
    }
  }
  for (const id of ["", "Case-1", "Case0 x", 'Case2"', "Case1\n", null]) {
    assert.throws(() => liveReplay(template, id, 1));
  }
  for (const count of [0, -1, NaN, "2", 0.5]) assert.throws(() => liveReplay(template, "Case0", count));
});

test("overlapping imports verify each syntax tree against its own source", () => {
  const model = readFileSync(new URL("ModuleOverlap.lean", import.meta.url), "utf8");
  const input = overlapReplay(model.replaceAll("Case0", "Case83"), "Case83", 7);
  assert.doesNotMatch(input, /READERS|FILES|ENTRIES|STEPS|Case0/);
  assert.equal(input.match(/by kernel_rfl/g).length, 9);
  assert.match(input, /overlapRoot% "Case83\.raw"/);
  for (let i = 1; i < 7; ++i) {
    assert.ok(input.includes('overlapBody% "Case83.' + i + '.raw"'));
    assert.ok(input.includes("input" + i + " = some tree" + i));
    assert.ok(input.includes("(input" + i + ".name,tree" + i + ")"));
    assert.ok(input.includes("Read.parsed read" + i + ")"));
  }
  for (const n of [0, 6, 8, "7"]) assert.throws(() => overlapReplay(model, "Case0", n));
  assert.throws(() => overlapReplay(model, 'Case0" file', 7));
});
