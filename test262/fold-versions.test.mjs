import assert from "node:assert/strict";
import test from "node:test";
import { observations,validateFolding } from "./fold-versions.mjs";
import { temporalNode } from "./temporal.mjs";

test("a case folding discrepancy requires the same group, direction and mode", () => {
  const first = observations();
  const second = structuredClone(first);
  second.node = temporalNode;
  for (const row of second.rows) row.values[0] = true;
  assert.equal(validateFolding(first,second).primaryDifferences,4);
  for (const mutate of [
    x => { x.rows[0].values[0] = true; },
    x => { x.rows[2].values[1] = false; },
    x => { x.rows[4].values[0] = false; },
    x => { x.rows[1].strict = false; },
    x => { x.rows.pop(); },
  ]) {
    const changed = structuredClone(first);
    mutate(changed);
    assert.throws(() => validateFolding(changed,second));
  }
  second.rows[0].values[0] = false;
  assert.throws(() => validateFolding(first,second));
});
