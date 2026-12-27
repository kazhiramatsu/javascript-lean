import assert from "node:assert/strict";
import test from "node:test";
import { setImmediate as next } from "node:timers/promises";
import { imports, schedule, slots } from "../tests/lean-schedule.mjs";

test("only earlier project imports become scheduling edges", () => {
  const files = { A: "import Lean\n", B: "import A\r\nimport A\n", C: "import Lean.Elab.Term\nimport B\nimport A\n" };
  const read = n => files[n];
  assert.deepEqual(imports(["A","B","C"], read), [[],[0],[1,0]]);
  assert.throws(() => imports(["B","A"], read), /must follow/);
  assert.throws(() => imports(["A","A"], read), /duplicate/);
  assert.throws(() => imports(["A"], () => "import A"), /must follow/);
});

test("parallel builds obey prerequisites and commit in order", async () => {
  const order = [0,1,2,3,4,5];
  const dependencies = [[],[],[0,1],[1],[2,3],[]];
  const finished = new Set(), published = [];
  let active = 0, peak = 0;
  const result = await schedule(order, "2", async n => {
    assert.ok(dependencies[n].every(parent => finished.has(parent)));
    peak = Math.max(peak, ++active);
    if (n === 0) await next();
    await next();
    finished.add(n);
    active--;
    return n * 3;
  }, { dependencies, commit(n, value, index) {
    assert.equal(index, n);
    assert.equal(value, n * 3);
    published.push(n);
  } });
  assert.equal(peak, 2);
  assert.equal(active, 0);
  assert.deepEqual(result, order.map(n => n * 3));
  assert.deepEqual(published, order);
  assert.notDeepEqual([...finished], order);
});

test("failures drain started jobs before returning and do not launch dependents", async () => {
  for (const failOnCommit of [false,true]) {
    const started = [], finished = [];
    await assert.rejects(schedule([0,1,2], 2, async n => {
      started.push(n);
      if (n === 0 && !failOnCommit) throw new Error("kernel failed");
      if (n === 1) await next();
      finished.push(n);
    }, { dependencies: [[],[],[0]], commit() { throw new Error("audit failed"); } }),
    failOnCommit ? /audit failed/ : /kernel failed/);
    assert.deepEqual(started, [0,1]);
    assert.deepEqual(finished, failOnCommit ? [0,1] : [1]);
  }
});

test("out of range job limits and invalid dependencies fail before any work", async () => {
  assert.equal(slots(), 1);
  assert.equal(slots("4"), 4);
  for (const n of ["", 0, -1, 1.5, 5, "02", "1e0", "4+2", Infinity, null]) assert.throws(() => slots(n));
  await assert.rejects(schedule([0], 4, () => assert.fail(), { dependencies: [[1]] }),
    /invalid Lean dependency/);
  assert.deepEqual(await schedule([], 1, () => assert.fail()), []);
});
