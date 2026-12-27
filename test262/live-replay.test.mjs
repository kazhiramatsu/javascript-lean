import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { liveReplay } from "./live-replay.mjs";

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
