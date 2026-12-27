import assert from "node:assert/strict";
import test from "node:test";
import { setImmediate as next } from "node:timers/promises";
import { imports, independentChecks, schedule, slots } from "../tests/lean-schedule.mjs";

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

test("preview diagnostics retain execution and audit failures across independent groups", async () => {
  const messages = [], ran = [], ready = [];
  const review = independentChecks(true, message => messages.push(message));
  await review.run(["One","Two","Three"], 2, async item => {
    ran.push(item);
    if (item === "One") { await next(); throw Error("bad declaration"); }
    return item;
  }, { commit(item) {
    if (item === "Two") throw Error("forbidden axiom");
    if (!review.failed()) ready.push(item);
  } });
  await review.run([{ offset: 5 }, { offset: 7 }], 1, ({ offset }) => {
    ran.push(offset);
    if (offset === 5) throw Error("bad source");
  });
  assert.deepEqual(ran, ["One","Two","Three",5,7]);
  assert.deepEqual(ready, []);
  assert.deepEqual(messages, ["Failed One — bad declaration", "Failed Two — forbidden axiom",
    "Failed batch-5 — bad source"]);
  assert.throws(() => review.requireSuccess(), e => e instanceof AggregateError && e.errors.length === 3);
  await assert.rejects(review.run(["One"], 1, () => {}, { dependencies: [[]] }), /cannot depend/);
});

test("successful previews have identical output and ordinary failures still stop", async () => {
  for (const preview of [true,false]) {
    const review = independentChecks(preview);
    assert.deepEqual(await review.run([2,5], 2, n => n*2), [4,10]);
    review.requireSuccess();
  }
  const seen = [];
  await assert.rejects(independentChecks().run([1,2], 1, x => {
    seen.push(x);
    throw Error("stop at one");
  }), /stop at one/);
  assert.deepEqual(seen, [1]);
});
