import assert from "node:assert/strict";
import test from "node:test";
import { validateStream, streamOrder, streamResults } from "./import-streams.mjs";

const stem = "for-await-resolution-and-error";
const files = ["a","b","poisoned"].map(x => "./" + stem + "-" + x + "_FIXTURE.js");
const row = { path: "test/language/expressions/dynamic-import/" + stem + "-agen-yield.js",
  phase: "positive", type: null, flags: ["async"], modes: ["sloppy","strict"],
  features: ["dynamic-import","async-iteration"], includes: ["asyncHelpers.js"],
  harness: ["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"] };
const profile = "asyncDynamicYieldPair";
const deps = files.map(specifier => ({ specifier }));

test("async generator clients require all three dependencies and exact helpers", () => {
  validateStream(row,profile,deps);
  assert.throws(() => validateStream(row,profile,deps.toReversed()));
  assert.throws(() => validateStream(row,profile,deps.slice(0,2)));
  assert.throws(() => validateStream(row,"asyncDynamicForAwaitGenerator",deps));
  for (const patch of [{ features: ["dynamic-import"] },{ flags: [] },{ modes: ["strict"] },
    { harness: row.harness.slice(1) },{ includes: ["compareArray.js"] }]) {
    assert.throws(() => validateStream({ ...row,...patch },profile,deps));
  }
});

test("the paired trace allows each valid interleaving and rejects missing predecessors", () => {
  const stream = validateStream(row,profile,deps);
  const verify = seq => streamOrder(stream,[...seq].map(n => files[n]),row.path);
  for (const word of ["001122","001212","010122","010212","012012"]) verify(word);
  for (const word of ["012","021012","001221","012102","001112","0120123"]) {
    assert.throws(() => verify(word));
  }
});

test("a second request must see the cached namespace or the same failed evaluation", () => {
  const stream = validateStream(row,profile,deps), requests = [...files,...files];
  const records = [42,39].map(x => ({ namespace: {x}, status: "evaluated", moduleRequests: [] }));
  records.push({ status: "errored", error: "foo", moduleRequests: [] });
  const modules = new Map(files.map((name,i) => [name,records[i]]));
  const evaluations = new Set(records);
  const replies = requests.map(name => {
    const r = modules.get(name);
    return { name, failed: r.status === "errored", result: r.namespace ?? r.error };
  });
  const check = () => streamResults({ path:row.path,stream },requests,modules,evaluations,replies);
  check();
  replies[5].result = "bar";
  assert.throws(check);
  replies[5].result = "foo";
  replies[3].result = {x:42};
  assert.throws(check);
});
