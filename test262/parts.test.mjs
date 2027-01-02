import assert from "node:assert/strict";
import { auditShare } from "./audits.mjs";
import test from "node:test";
import { queueCoverage } from "./queue-proofs.mjs";
import { numberShare } from "./number-strings.mjs";
import { assignment, collect, isolateBatches, plan, theoremNames, validate } from "./parts.mjs";

function sample(id, phase, profile) {
  return { profile, row: { path: "test/language/" + id + ".js", phase, sha256: "source-" + id,
    modes: id % 3 === 0 ? ["strict"] : ["sloppy", "strict"] } };
}
const cases = [
  ...Array.from({length: 19}, (_,i) => sample(i,"positive","positive")),
  ...Array.from({length: 14}, (_,i) => sample(i+19,"parse","assignment")),
];
const separate = [sample(33,"parse","imports"),sample(34,"parse","imports")];

test("deferred top-level await graphs get distinct kernel invocations", () => {
  const files = Array.from({length:4}, (_,i) => sample(i,"positive","moduleDeferredAsync"));
  const { batches } = plan(files,[],2);
  assert.deepEqual(batches.map(b => b.cases),files.map(file => [file]));
  assert.deepEqual(batches.map(b => b.offset),[0,1,2,3]);
});

test("isolated probes retain identities and all lanes without changing the production plan", () => {
  const { batches } = plan(cases,separate,2,[sample(35,"parse","imports")],[sample(36,"positive","diagnostic")]);
  const before = structuredClone(batches);
  const isolated = isolateBatches(batches);
  assert.deepEqual(batches,before);
  assert.equal(isolated.length,37);
  for (const [offset,task] of isolated.entries()) {
    const original = before.findLast(b => b.offset <= offset);
    assert.deepEqual(task,{...original,offset,cases:[original.cases[offset-original.offset]]});
  }
});
const env = { implementation: "abc", revision: "suite", lean: "4.37.1", node: process.version,
  modules: ["A", "B"], audit: ["A.first", "B.second"],
  groups: [{ name: "CheckA", start: 0, end: 1, bytes: 2 }, { name: "CheckB", start: 1, end: 2, bytes: 1 }] };

function fixture(workers, kernelOnly = [], diagnostics = []) {
  const work = plan(cases, separate, workers, kernelOnly, diagnostics);
  const parts = Array.from({length: workers}, (_, worker) => {
    const timingsMs = {};
    const audit = Object.fromEntries(auditShare(env,worker,workers).audit.map(key =>
      [key,key === "A.first" ? [] : ["propext"]]));
    const batches = assignment(work,worker).map(({ offset, cases, lane }) => {
      const proofs = cases.map(({row,profile},i) => {
        const { path, sha256, modes } = row;
        const audit = Object.fromEntries(theoremNames(row,offset+i,lane,profile).map(name => [name,[]]));
        return { path, sha256, profile, modes, audit };
      });
      timingsMs["batch-" + offset] = 7;
      return { offset, proofs, replayMs: 7 };
    });
    return { worker, workers, environment: env, ok: true, threads: 1, lean: env.lean, node: env.node,
      modules: env.modules, audit, batches, timingsMs, totalMs: 100,
      numberChecks: numberShare(worker, workers),
      realmNames: ["assert","print"], objectChecks: { matches: 7 } };
  });
  return { work, parts };
}

test("a worker records the process limit separately from Lean threads", () => {
  const { work, parts } = fixture(3);
  for (const part of parts) part.jobs = 4;
  const report = collect(work, env, parts);
  assert.equal(report.jobs, 4);
  assert.equal(report.threads, 1);
  for (const invalid of [1, 0, "4", 5, null]) {
    parts[1].jobs = invalid;
    assert.throws(() => collect(work, env, parts));
  }
});

test("a worker has to supply exactly the helper proofs required by its assigned sources", () => {
  const { work, parts } = fixture(3);
  const key = "byteConversionValues.js";
  const sig = "JsProof.Test262.ByteConversionValues.verified";
  for (const task of work.batches.slice(0, 2)) {
    task.cases[0] = { ...task.cases[0], row: { ...task.cases[0].row, includes: [key] } };
    const worker = parts[task.worker];
    assert.throws(() => collect(work, env, parts), /helper replay/);
    worker.timingsMs.ByteConversionValues = 12;
    assert.throws(() => collect(work, env, parts));
    worker.harnessProofs = { [key]: {
      sha256: "33d19f8bec615dcaf7a99298035df4f7155fe371ff33e54fef2fdb78b658c3da",
      bytes: 20501, audit: { [sig]: ["propext"] },
    } };
  }
  assert.deepEqual(collect(work, env, parts).harnessProofs, parts[0].harnessProofs);
  for (const patch of [{ sha256: "modified" }, { bytes: 5 }, { audit: { [sig]: ["sorryAx"] } },
    { audit: { [sig]: [] } }]) {
    const groups = structuredClone(parts);
    Object.assign(groups[1].harnessProofs[key], patch);
    assert.throws(() => collect(work, env, groups));
  }
  parts[2].harnessProofs = parts[0].harnessProofs;
  assert.throws(() => collect(work, env, parts));
});

test("a diagnostic stays outside proof coverage and requires its own theorem", () => {
  for (const count of [1, 3]) {
    const { work, parts } = fixture(count, [], [sample(35,"positive","dataViewEdition")]);
    const result = collect(work, env, parts);
    assert.equal(result.proofs.length, cases.length);
    assert.equal(result.differences.proofs.length, separate.length);
    assert.equal(result.profiles.dataViewEdition, undefined);
    assert.equal(result.diagnostics.replayMs, 7);
    assert.deepEqual(result.diagnostics.proofs[0].audit, { "Case35.diagnostic": [] });
    const task = work.batches.at(-1);
    const batch = parts[task.worker].batches.at(-1);
    batch.proofs[0].audit = { "Case35.proved": [] };
    assert.throws(() => collect(work, env, parts), /wrong theorem list/);
  }
});

test("scope traces use small groups while retaining global case numbers", () => {
  const inputs = Array.from({ length: 18 }, (_, i) => sample(i, "positive", i < 9 ? "withScope" : "positive"));
  const { batches } = plan(inputs, [], 2);
  assert.deepEqual(batches.map(b => [b.offset,b.cases.length]), [[0,4],[4,4],[8,1],[9,8],[17,1]]);
  assert.deepEqual(batches.flatMap(b => b.cases), inputs);
  const tails = inputs.slice(0, 2).map(item => ({ ...item, profile: "withScopeTail" }));
  assert.deepEqual(plan(tails, [], 2).batches.map(b => b.cases.length), [1,1]);
});

test("heap-intensive key conversions and disposal traces use private reductions", () => {
  for (const family of ["arrayPrimitive", "resourceEffect", "resourceEffectAsync", "resourceEffectMoveAsync"]) {
    const inputs = ["arraySize", "arraySize", family, family, "arrayEdge", "arrayEdge"]
      .map((profile,i) => sample(i, "positive", profile));
    for (const workers of [1,4]) {
      const { batches } = plan(inputs, [], workers);
      assert.deepEqual(batches.map(b => [b.offset,b.cases.length]), [[0,2],[2,1],[3,1],[4,2]]);
      assert.deepEqual(batches.flatMap(b => b.cases), inputs);
    }
  }
});

test("stream arrays have independent heaps and retain stable case numbers", () => {
  const inputs = ["iteratorStream", "iteratorStream", "iteratorStreamArray", "iteratorStreamArray",
    "iteratorStreamArray", "iteratorStreamArray", "iteratorAccess", "iteratorAccess"]
    .map((profile, i) => sample(i, "positive", profile));
  for (const workers of [1, 4]) {
    const { batches } = plan(inputs, [], workers);
    assert.deepEqual(batches.map(b => [b.offset, b.cases.length]), [[0,2],[2,1],[3,1],[4,1],[5,1],[6,2]]);
    assert.deepEqual(batches.flatMap(b => b.cases), inputs);
  }
});

test("a large positive source gets a separate process and keeps its case number", () => {
  const inputs = cases.slice(0, 7).map((item, i) => ({ ...item,
    source: "é".repeat(i === 0 || i === 3 || i === 4 || i === 6 ? 2048 : 2047) }));
  for (const workers of [1, 3]) {
    const { batches } = plan(inputs, [], workers);
    assert.deepEqual(batches.map(b => b.cases.length), [1, 2, 1, 1, 1, 1]);
    assert.deepEqual(batches.map(b => b.offset), [0, 1, 3, 4, 5, 6]);
    assert.deepEqual(batches.flatMap(b => b.cases), inputs);
  }
});

test("large evaluation traces split on UTF-8 byte length without affecting adjacent proofs", () => {
  for (const profile of ["searchEffects", "arrayEdit", "arrayRange", "arrayRangeCompare",
    "objectLiteral", "objectLiteralProperties", "temporalDelta"]) {
    const inputs = [1535, 1535, 1536, 1535, 1535].map((size,i) => ({
      ...sample(i, "positive", profile), source: "é" + "a".repeat(size - 2),
    }));
    const { batches } = plan(inputs, [], 2);
    assert.deepEqual(batches.map(b => [b.offset, b.worker, b.cases.length]), [[0,0,2], [2,1,1], [3,0,2]]);
    assert.deepEqual(batches.flatMap(b => b.cases), inputs);
  }
});

test("disagreements and unobserved cases keep distinct lanes for the same proof rule", () => {
  const { work, parts } = fixture(3, [sample(35,"parse","imports")]);
  const result = collect(work, env, parts);
  assert.deepEqual(result.kernelOnly.proofs.map(p => p.path), ["test/language/35.js"]);
  assert.deepEqual(Object.keys(result.kernelOnly.proofs[0].audit), ["Case35.sloppy", "Case35.strict", "Case35.sloppyStop", "Case35.strictStop"]);
  assert.equal(result.kernelOnly.replayMs, 7);
  assert.equal(result.differences.proofs.length, 2);
  assert.equal(result.proofs.length, cases.length);
});

test("serial and striped replay have the same source order, theorem names and modes", () => {
  let first;
  for (let count = 1; count <= 6; count++) {
    const { work, parts } = fixture(count);
    const result = collect(work, env, parts);
    assert.equal(result.workers,count);
    assert.deepEqual(result.proofs.map(p => p.path), cases.map(x => x.row.path));
    assert.deepEqual(result.differences.proofs.map(p => p.path), separate.map(x => x.row.path));
    assert.deepEqual(Object.keys(result.proofs[18].audit), ["Case18.proved", "Case18.composed"]);
    assert.deepEqual(Object.keys(result.proofs[19].audit), ["Case19.sloppy","Case19.strict","Case19.sloppyStop","Case19.strictStop"]);
    assert.deepEqual(Object.keys(result.differences.proofs[0].audit), ["Case33.strict", "Case33.strictStop"]);
    assert.equal(result.replayMs,35);
    assert.equal(result.differences.replayMs,7);
    first ??= result;
    for (const k of ["proofs", "profiles", "audit", "differences"]) assert.deepEqual(result[k], first[k]);
  }
  for (const n of [0, -1, 2.1, 7, 129]) assert.throws(() => plan(cases,separate,n));
  const {work} = fixture(3);
  for (const i of [-1, 0.1, 3]) assert.throws(() => assignment(work,i));
});

test("the worker accepts intrinsic constructors and rejects non-identifier names", () => {
  const { work, parts } = fixture(1);
  const p = parts[0];
  p.realmNames.push("Array", "TypeError", "INFINITY");
  assert.doesNotThrow(() => validate(work, env, p, 0));
  for (const invalid of ["", "0name", "bad key", "$262", "a.b", null]) {
    assert.throws(() => validate(work, env, { ...p, realmNames: [...p.realmNames, invalid] }, 0));
  }
});

test("the collector rejects moving a valid audit receipt between workers", () => {
  const { work, parts } = fixture(3);
  const owners = parts.filter(p => Object.hasOwn(p.audit, "A.first"));
  const other = parts.find(p => !Object.hasOwn(p.audit, "A.first"));
  other.audit["A.first"] = owners[0].audit["A.first"];
  delete owners[0].audit["A.first"];
  assert.throws(() => collect(work,env,parts), /wrong theorem list/);
});

test("the collector rejects incomplete, duplicate, incompatible and mixed results", () => {
  const { work, parts } = fixture(3);
  for (const items of [parts.slice(1), [...parts,parts[0]], parts.toReversed(),
    [parts[0],parts[1],parts[1]]]) assert.throws(() => collect(work, env, items));
  for (const change of [
    p => { p.ok=false; }, p => { p.threads=2; }, p => { p.workers=2; },
    p => { p.environment.revision="other"; }, p => { p.environment.implementation="old"; },
    p => { p.lean="other"; }, p => { p.node="other"; }, p => { p.modules.pop(); },
    p => { p.audit["A.first"]=["sorryAx"]; }, p => { p.audit["B.second"]=[]; },
    p => { p.numberChecks--; }, p => { delete p.numberChecks; },
    p => { p.audit["extra"]=[]; }, p => { p.objectChecks.matches++; },
    p => { p.realmNames=[]; }, p => { p.realmNames.reverse(); },
    p => { p.realmNames.push("print"); }, p => { p.realmNames[0]="different"; },
    p => { p.batches.pop(); }, p => { p.batches.reverse(); },
    p => { p.batches[0].proofs.pop(); }, p => { p.batches[0].offset++; },
    p => { p.totalMs=-1; }, p => { p.batches[0].replayMs++; },
  ]) {
    const items=structuredClone(parts);
    change(items[1]);
    assert.throws(() => collect(work,env,items), String(change));
  }
});

test("the collector independently checks the entire ordered list of module dependencies", () => {
  const { work, parts } = fixture(1);
  const item = structuredClone(work);
  const c = item.batches[0].cases[0], p = parts[0].batches[0].proofs[0];
  c.profile = p.profile = "resolution";
  c.row.phase = "resolution";
  c.row.modes = p.modes = ["module"];
  p.audit = { "Case0.module": [], "Case0.moduleRun": [] };
  c.dependencies = ["a", "b"].map(name => ({ path: "test/language/" + name + ".js",
    specifier: "./" + name + ".js", source: "export {};", sha256: "hash" + name }));
  const check = () => validate(item, env, parts[0], 0);
  assert.throws(check);
  const correct = c.dependencies.map(({ source, ...r }) => r);
  p.dependencies = correct;
  check();
  for (const invalid of [[], correct.toReversed(), [correct[0], correct[0]],
    correct.map(r => ({ ...r, path: "other" })), correct.map(r => ({ ...r, sha256: "changed" })),
    correct.map(r => ({ ...r, specifier: "./renamed.js" }))]) {
    p.dependencies = invalid;
    assert.throws(check);
  }
});

test("each worker must provide the exact audited proposition for each complete source", () => {
  const { work, parts } = fixture(2);
  for (const change of [
    p => { p.dependencies=[]; }, p => { p.modes=[]; }, p => { p.path="another"; }, p => { p.profile="other"; },
    p => { p.sha256="stale"; }, p => { p.audit={}; },
    p => { p.audit={"Case0.strict": []}; }, p => { p.audit["Case0.proved"]=["Classical.choice"]; },
    p => { p.audit["Case0.proved"]=["propext","propext"]; },
  ]) {
    const part=structuredClone(parts[0]);
    change(part.batches[0].proofs[0]);
    assert.throws(() => validate(work, env, part, 0), String(change));
  }
});

test("worker samples map to timed processes and agree on the platform", () => {
  const { work, parts } = fixture(3);
  for (const part of parts) {
    part.usage = { system: "linux", arch: "x64",
      commands: Object.fromEntries(Object.keys(part.timingsMs).map(k =>
        [k,{ rssBytes: 123456, userMs: 10, systemMs: 0 }])) };
  }
  const result = collect(work, env, parts);
  assert.deepEqual(Object.keys(result.usage.commands), Object.keys(result.timingsMs));
  assert.equal(result.usage.commands["0/batch-0"].rssBytes, 123456);
  for (const change of [
    p => { delete p.usage; },
    p => { p.usage.system = "darwin"; },
    p => { p.usage.arch = "arm64"; },
    p => { delete p.usage.commands["batch-0"]; },
    p => { p.usage.commands["batch-0"].rssBytes = 0; },
    p => { p.usage.commands["batch-0"].userMs = -1; },
    p => { p.usage.commands["batch-0"].systemMs = 0.5; },
    p => { p.usage.commands.extra = p.usage.commands["batch-0"]; },
  ]) {
    const input = structuredClone(parts);
    change(input[0]);
    assert.throws(() => collect(work, env, input), String(change));
  }
});

test("promise evidence stays separate from conformance and rejects stale worker proofs", () => {
  const row = sample(1,"positive","asyncHead").row;
  const evidence = (i,profile,lane) => ({profile,...row,
    audit:Object.fromEntries(theoremNames(row,i,lane,profile).map(k => [k,[]]))});
  const head = evidence(4,"asyncHead","review");
  const linked = evidence(5,"asyncChainAwait","review");
  const rejected = evidence(6,"asyncChainRejected","diagnostics");
  const getter = evidence(7,"asyncGeneratorGetter","review");
  assert.deepEqual(Object.keys(getter.audit),["Case7.proved","Case7.composed","Case7.returnProtocol"]);
  assert.throws(() => queueCoverage([{...getter,audit:{"Case7.proved":[],"Case7.returnProtocol":[]}}],[]));
  assert.throws(() => queueCoverage([{...getter,audit:{"Case7.proved":[]}}],[]));
  assert.throws(() => queueCoverage([],[getter]));
  assert.deepEqual(queueCoverage([head,linked,getter],[rejected]),{
    native:{files:2,variants:4},reactions:{files:2,variants:4},
    returnProtocol:{files:1,variants:2},diagnostics:{files:1,variants:2},
  });
  assert.throws(() => queueCoverage([rejected],[]));
  assert.throws(() => queueCoverage([],[head]));
  const missing = { "Case5.proved": [], "Case5.queue": [] };
  assert.throws(() => queueCoverage([{...linked,audit:missing}],[]));
  assert.throws(() => queueCoverage([{...linked,audit:{...missing,"Case4.reactions":[]}}],[]));
  assert.throws(() => queueCoverage([{...linked,audit:{...linked.audit,"Case5.reactions":["Quot.sound"]}}],[]));
  assert.throws(() => queueCoverage([head],[{...rejected,audit:{"Case6.diagnostic":[]}}]));
  assert.throws(() => queueCoverage([{...head,audit:{...head.audit,"Case4.queue":["Classical.choice"]}}],[]));
  assert.throws(() => theoremNames({...row,phase:"parse"},0,"review","asyncHead"));
});
