// A preview consumes a complete worker set and emits a separate proposal.
// Only a local replay can write to the tracked milestone files.
import assert from "node:assert/strict";
import { validateLabel } from "./coverage.mjs";

const usage = "usage: node test262/run.mjs [--record MILESTONE | --suggest | --worker INDEX COUNT" +
  " | --collect DIRECTORY COUNT | --preview DIRECTORY COUNT MILESTONE]";

// Test262 workers count from zero. The Node test runner counts from one.
export function testShard(args) {
  const { worker, item, count } = options(args);
  assert.ok(worker, usage);
  return (Number(item) + 1) + "/" + count;
}

export function options(args) {
  const [mode, item, count, proposed] = args;
  const record = mode === "--record", discover = mode === "--suggest";
  const worker = mode === "--worker", preview = mode === "--preview";
  const collect = mode === "--collect" || preview;
  const label = record ? item : preview ? proposed : undefined;
  if (worker || collect) {
    assert.equal(args.length, preview ? 4 : 3, usage);
    assert.match(count, /^[1-9]\d{0,2}$/, usage);
    assert.ok(Number(count) <= 128 && item.length > 0, usage);
    if (worker) {
      assert.match(item, /^(0|[1-9]\d{0,2})$/, usage);
      assert.ok(Number(item) < Number(count), usage);
    }
  } else {
    assert.ok(!args.length || (discover && args.length === 1) || (record && args.length === 2), usage);
  }
  if (preview || record) {
    validateLabel(label);
    assert.ok(label.trim().length, usage);
  }
  return { label, record, discover, worker, preview, collect,
    count: worker || collect ? Number(count) : 1, item };
}
