import assert from "node:assert/strict";
import test from "node:test";
import { options, testShard } from "./options.mjs";

test("each worker requests a distinct one-based Node test shard", () => {
  for (const count of [1, 4, 16, 128]) {
    for (let i = 0; i < count; i++) {
      assert.equal(testShard(["--worker",String(i),String(count)]), (i+1) + "/" + count);
    }
  }
  for (const args of [[], ["--worker","-1","2"], ["--worker","1","1"], ["--worker","0","0"],
      ["--worker","00","16"], ["--collect","dir","3"]]) assert.throws(() => testShard(args));
});

test("preview and ordinary collection cannot overwrite the tracked milestones", () => {
  const preview = options(["--preview", "results", "16", "Proof candidate"]);
  assert.ok(preview.preview && preview.collect && !preview.worker && !preview.record);
  assert.equal(preview.count, 16);
  assert.equal(preview.item, "results");
  assert.equal(preview.label, "Proof candidate");
  const merged = options(["--collect", "results", "16"]);
  assert.ok(merged.collect && !merged.preview && !merged.record);
  assert.equal(merged.label, undefined);
  const fresh = options(["--record", "Fresh replay"]);
  assert.ok(fresh.record && !fresh.collect && !fresh.preview);
  assert.equal(fresh.count, 1);
  assert.ok(options(["--suggest"]).discover);
  assert.ok(options(["--worker", "127", "128"]).worker);
});

test("reject malformed counts, worker indices, labels and mixed modes before inventory", () => {
  for (const bad of [
    ["--preview"], ["--preview", "", "2", "A"], ["--preview", "dir", "2"],
    ["--preview", "dir", "0", "A"], ["--preview", "dir", "129", "A"],
    ["--preview", "dir", "01", "A"], ["--preview", "dir", "2", "  "],
    ["--preview", "dir", "2", "invalid;label"], ["--preview", "dir", "2", "A", "--record"],
    ["--record", "a", "--preview"], ["--record"], ["--record", ""],
    ["--collect", "dir", "2", "A"], ["--collect", "dir", "NaN"],
    ["--worker", "0", "0"], ["--worker", "-1", "2"], ["--worker", "2", "2"],
    ["--worker", "1", "2", "--record"], ["--suggest", "--record"], ["--unknown"],
  ]) assert.throws(() => options(bad), bad.join(" "));
});
