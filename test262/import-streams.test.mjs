import assert from "node:assert/strict";
import test from "node:test";
import { errorPath, errorTarget } from "./import-errored.mjs";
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

test("a failed evaluation preserves the original exception identity on both requests", () => {
  const file = { ...row, path:errorPath, features:["dynamic-import"] };
  const inputs = [{specifier:errorTarget}];
  const stream = validateStream(file,"asyncDynamicErrored",inputs);
  assert.throws(() => validateStream(file,"asyncDynamicErrored",deps));
  const requests = [errorTarget,errorTarget], error = new Error("boom");
  const record = {status:"errored", error, moduleRequests:[]};
  const replies = requests.map(name => ({name, failed:true, result:error}));
  const modules = new Map([[errorTarget,record]]), evaluations = new Set([record]);
  const check = () => streamResults({path:errorPath,stream},requests,modules,evaluations,replies);
  assert.equal(check(),error);
  replies[1].result = new Error("boom");
  assert.throws(check);
  replies[1].result = error;
  evaluations.add({...record});
  assert.throws(check);
  evaluations.delete(record);
  assert.throws(check);
});

test("the primitive conversion client requires both namespaces in await order", () => {
  const file = { ...row, path:"test/language/expressions/dynamic-import/custom-primitive.js", features:["dynamic-import"] };
  const inputs = ["./custom-tostring_FIXTURE.js","./custom-valueof_FIXTURE.js"].map(specifier => ({specifier}));
  assert.equal(validateStream(file,"asyncDynamicCoerce",inputs).same,4);
  assert.throws(() => validateStream(file,"asyncDynamicCoerce",inputs.toReversed()));
  assert.throws(() => validateStream(file,"asyncDynamicCoerce",inputs.slice(1)));
  assert.throws(() => validateStream(file,"asyncDynamicErrored",inputs));
});

test("indirect resolution separates request order, settlement order and referrers", () => {
  const path = "test/language/expressions/dynamic-import/indirect-resolution.js";
  const file = { ...row, path, features:["dynamic-import"], includes:[], harness:row.harness.slice(0,3) };
  const requests = ["./indirect-resolution-1_FIXTURE.js","./indirect-resolution-2_FIXTURE.js"];
  const inputs = requests.map(specifier => ({specifier}));
  const stream = validateStream(file,"asyncDynamicIndirect",inputs);
  assert.throws(() => validateStream(file,"asyncDynamicIndirect",inputs.toReversed()));
  const leaf = {default:42}, imported = Promise.resolve(leaf);
  const records = [{default:imported},leaf].map(namespace => ({namespace,status:"evaluated",moduleRequests:[]}));
  const modules = new Map(requests.map((name,i) => [name,records[i]])), evaluations = new Set(records);
  const replies = requests.map((name,i) => ({name,failed:false,result:records[i].namespace}));
  const refs = [{},records[0]];
  const check = () => streamResults({path,stream},requests,modules,evaluations,replies,refs);
  assert.equal(check().imported,imported);
  replies.reverse();
  assert.equal(check().target,leaf);
  refs[1] = refs[0];
  assert.throws(check);
  refs[1] = records[0];
  replies[0].result = {default:42};
  assert.throws(check);
});

test("a direct eval request depends on the same self-re-exporting module", () => {
  const path = "test/language/expressions/dynamic-import/usage-from-eval.js";
  const file = { ...row, path, features:["dynamic-import"], includes:[], harness:row.harness.slice(0,3) };
  const name = "./module-code_FIXTURE.js", inputs = [{specifier:name}];
  const stream = validateStream(file,"asyncDynamicEval",inputs);
  assert.throws(() => validateStream(file,"asyncDynamicEval",[]));
  const result = {default:42,indirect:"Test262",local1:"Test262",renamed:"TC39"};
  const mod = {namespace:result,status:"evaluated",moduleRequests:inputs};
  const modules = new Map([[name,mod]]), evaluations = new Map([[mod,{}]]);
  const replies = [{name,failed:false,result}];
  const check = () => streamResults({path,stream},[name],modules,evaluations,replies);
  assert.equal(check().target,result);
  mod.moduleRequests = [];
  assert.throws(check);
  mod.moduleRequests = inputs;
  result.indirect = 42;
  assert.throws(check);
});
