import test from "node:test";
import assert from "node:assert/strict";
import { auditCost, batchCost, distribute } from "./builds.mjs";
import { assignment, collect, plan, requireLocalImports, theoremNames, validate } from "./parts.mjs";
import { numberShare } from "./number-strings.mjs";
import { modelFile, modelRoot } from "../tests/lean-schedule.mjs";

test("shared model projections must be registered and shipped from the same source", () => {
  const local = new Set(["JModelArrayClient.lean", "FlowLinear.lean"]);
  const registered = new Set(["FlowLinear"]);
  const path = "test262/ReplayArrayFlat.lean";
  assert.equal(modelFile("FlowLinear"), "lean/FlowLinear.lean");
  assert.equal(modelRoot("JModelArrayClient"), "jscert");
  assert.equal(modelFile("JModelArrayClient"), "jscert/JModelArrayClient.lean");
  assert.throws(() => requireLocalImports(path, "import JModelAbsent", local, registered),
    /missing module JModelAbsent/);
  assert.throws(() => requireLocalImports(path, "import JModelArrayClient", local, registered),
    /unregistered module JModelArrayClient/);
  registered.add("JModelArrayClient");
  requireLocalImports(path, "import JModelArrayClient\nimport FlowLinear", local, registered);
});

test("local imports must be registered before worker distribution", () => {
  const local = new Set(["A.lean", "B.lean"]);
  const registered = new Set(["A"]);
  const text = "import Lean.Elab.Term\nimport A\nimport B\r\n";
  for (const path of ["lean/C.lean", "test262/ReplayC.lean", "tests/CheckC.lean"]) {
    assert.throws(() => requireLocalImports(path, text, local, registered),
      { message: path + " imports unregistered module B" });
    requireLocalImports(path, text, local, new Set(["A", "B"]));
    requireLocalImports(path,"import Init\nimport ReplayBasis",local,registered);
    assert.throws(() => requireLocalImports(path,"import ObjectMissing",local,registered),
      { message:path + " imports missing module ObjectMissing" });
  }
});

const env = {
  node: process.version, lean: "4.37.1",
  modules: ["Common","Left","Right","Deep","Unreferenced","Leaf"],
  groups: [
    { name: "Small", start: 0, end: 1, bytes: 20 },
    { name: "Large", start: 1, end: 3, bytes: 9000 },
  ],
  audit: ["Small.x","Large.y","Large.z"],
};
const files = {
  "lean/Common": "import Lean.Elab.Term",
  "lean/Left": "import Common", "lean/Right": "import Common",
  "lean/Deep": "import Left\nimport Left", "lean/Unreferenced": "", "lean/Leaf": "import Unreferenced",
  "tests/Small": "import Right", "tests/Large": "import Deep",
  "test262/Prelude": "import Common", "test262/ReplayA": "import ReplayBasis\nimport Deep",
  "test262/ReplayB": "import Right", "test262/ReplayC": "import Common",
};
function read(path) {
  return files[path.slice(0, -5)] ?? "";
}
function source(i, profile) {
  return { profile, row: { path: "test/" + i + ".js", phase: "positive",
    sha256: "digest-" + i, modes: ["strict"] } };
}
const sources = Array.from({ length: 113 }, (_,i) => source(i, i < 80 ? "A" : i < 112 ? "B" : "C"));
const unit = name => "Replay" + name;

function sample() {
  const draft = plan(sources, [source(113, "B")], 5);
  const work = distribute(draft, env, unit, read);
  const parts = work.builds.map(({ modules, checks, audit }, worker) => {
    const timingsMs = Object.fromEntries([...modules, ...checks].map(k => [k,1]));
    const batches = assignment(work,worker).map(task => {
      timingsMs["batch-" + task.offset] = 3;
      return { offset: task.offset, replayMs: 3, proofs: task.cases.map(({profile,row}, i) => ({
        ...row, profile, audit: { [theoremNames(row, task.offset+i, task.lane)[0]]: [] },
      })) };
    });
    return {
      worker, workers: work.workers, modules, batches, environment: env, jobs: 4,
      ok: true, threads: 1, node: env.node, lean: env.lean, timingsMs, totalMs: 100,
      numberChecks: numberShare(worker,work.workers), audit: Object.fromEntries(audit.map(k => [k,[]])),
      objectChecks: {}, realmNames: ["assert"],
    };
  });
  return { draft, work, parts };
}

test("placement charges for proof work independently of the lane and diagnostic outcome", () => {
  const tasks = plan(sources,[],1).batches;
  const sample = tasks[0];
  const cost = (profile,lane = "review") => batchCost({...sample,profile,lane});
  assert.ok(cost("binding") > cost("bindings"));
  assert.ok(cost("classProperties") > cost("properties"));
  assert.ok(cost("temporalGetter") < cost("temporalConstructor"));
  assert.ok(cost("keyedBrand") < cost("keyedTable"));
  assert.ok(cost("typedArrayResize") > cost("typedArrayIndex"));
  assert.ok(cost("stringCase") > cost("longLiteral"));
  assert.ok(cost("longLiteral") > cost("binary"));
  assert.ok(cost("unicodeSets") < cost("propertyEscapes"));
  assert.equal(cost("asyncElements"),cost("asyncElements","differences"));
  assert.ok(cost("newFamily") > 0);
  assert.ok(batchCost({...sample,cases:sample.cases.slice(1)}) < batchCost(sample));
});

test("a single dense proof can outweigh several ordinary full batches", () => {
  const cost = (profile, n = 1, lane = "proofs") => batchCost({
    profile, lane, cases: Array.from({length:n}, () => ({source:"x"})),
  });
  assert.ok(cost("regExpFoldMatrix") > cost("regExpArray", 8));
  assert.ok(cost("regExpDuckApply") > cost("regExpModifier", 8));
  assert.ok(cost("temporalHalfPoint") > cost("temporalInvalid", 8));
  assert.ok(cost("iteratorResizeCallback") > cost("iteratorResize"));
  assert.equal(cost("regExpFoldMatrix"), cost("regExpFoldMatrix", 1, "differences"));
});

test("long operator placement uses source bytes independently of split hints or mode", () => {
  const cost = (source, lane = "review", extra = {}) =>
    batchCost({ profile: "operatorGroups", cases: [{ source, ...extra }], lane });
  const text = "x".repeat(3072);
  assert.ok(cost(text) > cost("x"));
  assert.equal(cost(text), cost("é".repeat(1536)));
  assert.equal(cost("x".repeat(640 * 3)), 2 + 3);
  assert.equal(cost("x".repeat(640 * 3 + 1)), 2 + 4);
  assert.equal(batchCost({ profile: "operatorSequence", cases: [{ source: text }] }),cost(text));
  assert.equal(cost(text), cost(text, "differences", { groups: ["x"], modes: ["strict"] }));
  assert.equal(batchCost({ profile: "operatorGroups", cases: [{ source: text }, { source: "x" }] }),
    cost(text) + cost("x") - 2);
});

test("calendar tables are charged by original bytes and keep a single batch overhead", () => {
  const cost = (profile,...sources) => batchCost({
    profile,cases:sources.map(source=>({source})),
  });
  for (const profile of ["temporalDay","temporalBoundary","temporalSeries","temporalRows",
      "temporalPairDate", "temporalPairTime", "temporalPairMonth", "temporalPairZoned",
      "temporalWrap", "temporalMatrixDate", "temporalMatrixTime", "temporalMatrixZoned", "temporalMatrixMonth",
      "temporalDistance","temporalCycle","temporalSpan","temporalYearTable","temporalFrom","temporalMoveISO","temporalMoveDate","temporalMoveTime","temporalMoveZoned","temporalMoveMonth"]) {
    const body = "x".repeat(10240);
    assert.equal(cost(profile,""),4);
    assert.ok(cost(profile,body) > cost(profile,body.slice(0,2000)));
    assert.equal(cost(profile,body),cost(profile,"é".repeat(5120)));
    assert.equal(cost(profile,body,body),2*cost(profile,body)-2);
  }
});

test("similar size calendar scripts account for different proof densities", () => {
  const cases = [{source:"a".repeat(3000)}];
  const cost = profile => batchCost({profile,cases});
  assert.ok(cost("temporalMatrixMonth") > cost("temporalMoveMonth"));
  assert.ok(cost("temporalMoveMonth") > cost("temporalBoundary"));
  assert.ok(cost("temporalBoundary") > cost("temporalWrap"));
});

test("a medium family can share a single prelude without losing independent audits", () => {
  const batches = Array.from({length:30},(_,i) => ({
    offset:i*8, profile:i < 12 ? "stringCase" : "longLiteral",
    cases:Array.from({length:8}, () => ({source:""})),
  }));
  const library = profile => profile === "stringCase" ? "ReplayC" : "ReplayA";
  const work = distribute({workers:4,batches},env,library,read);
  const owners = kind => new Set(work.batches.filter(t => t.profile === kind).map(t => t.worker));
  assert.equal(owners("stringCase").size,4);
  assert.equal(owners("longLiteral").size,1);
  assert.deepEqual(work.batches.map(t=>t.offset),batches.map(t=>t.offset));
  assert.equal(work.builds.filter(b=>b.checks.includes("Large")).length,2);
  assert.ok(work.builds.filter(b=>b.modules.includes("Deep")).length >= 2);
  assert.deepEqual(work,distribute({workers:4,batches},env,library,read));
});

test("proof bodies guide placement independently of long import or axiom lists", () => {
  const pre = "import Shared\n#print axioms JsProof.Example\n".repeat(100);
  const plain = "theorem example : check = true := by kernel_rfl\n".repeat(40);
  const raw = 'theorem example : check r#"x"# = true := by kernel_rfl\n'.repeat(40);
  assert.equal(auditCost("Tiny", pre), 1);
  assert.equal(auditCost("Tests", pre + plain), auditCost("Tests", plain));
  assert.ok(auditCost("Tests", raw) > auditCost("Tests", plain));
  assert.ok(auditCost("Test262AsyncForWriteTests", plain) > auditCost("Tests", plain));
});

test("model and audit commands cannot share a timing key", () => {
  const collision = { ...env, groups: [{ ...env.groups[0], name: "Left" }, env.groups[1]] };
  for (const workers of [1, 2, 5]) {
    const draft = plan(sources, [], workers);
    assert.throws(() => distribute(draft, collision, unit, () => assert.fail("read before validation")),
      /duplicate Lean command Left/);
  }
});

test("build placement retains original offsets, imports, and two independent copies", () => {
  const { draft, work, parts } = sample();
  assert.deepEqual(work, distribute(draft,env,unit,read));
  const records = p => p.batches.map(({lane,offset,cases}) => [lane,offset,cases]);
  assert.deepEqual(records(work), records(draft));
  const count = (key,name) => work.builds.filter(b => b[key].includes(name)).length;
  for (const name of env.modules) assert.ok(count("modules",name) >= 2);
  for (const { name } of env.groups) assert.equal(count("checks",name), 2);
  for (const [worker, build] of work.builds.entries()) {
    const tasks = assignment(work,worker);
    assert.ok(tasks.length && build.modules.includes("Common"));
    assert.deepEqual(build.modules, env.modules.filter(n => build.modules.includes(n)));
    if (build.modules.includes("Leaf")) assert.ok(build.modules.includes("Unreferenced"));
    if (build.modules.includes("Deep")) assert.ok(build.modules.includes("Left"));
    if (tasks.some(t => t.profile === "A") || build.checks.includes("Large")) assert.ok(build.modules.includes("Deep"));
    if (tasks.some(t => t.profile === "B") || build.checks.includes("Small")) assert.ok(build.modules.includes("Right"));
  }
  const report = collect(work, env, parts);
  assert.deepEqual(report.modules, env.modules);
  assert.deepEqual(report.moduleBuilds, parts.map(p => p.modules.length));
  assert.ok(report.moduleBuilds.some(n => n < env.modules.length));
  assert.deepEqual(Object.keys(report.audit), env.audit);
  assert.deepEqual(report.proofs.map(p => p.path), sources.map(c => c.row.path));
  assert.equal(report.differences.proofs.length,1);
});

test("the collector rejects missing, extra or unmeasured builds, even with the right proof count", () => {
  const {work,parts} = sample();
  const index = parts.findIndex(p => p.modules.length < env.modules.length);
  const part = parts[index], extra = env.modules.find(n => !part.modules.includes(n));
  for (const mutate of [
    p => { p.modules.pop(); }, p => { p.modules.push(extra); },
    p => { delete p.timingsMs.Common; }, p => { p.timingsMs[extra] = 1; },
  ]) {
    const copy = structuredClone(part);
    mutate(copy);
    assert.throws(() => validate(work, env, copy, index));
  }
  const owner = work.builds.findIndex(b => b.checks.includes("Small"));
  const changed = structuredClone(parts[owner]);
  delete changed.timingsMs.Small;
  assert.throws(() => validate(work, env, changed, owner), /wrong audit receipt/);
  // Even a faulty plan cannot count a single build as two.
  const holders = work.builds.flatMap((b,i) => b.modules.includes("Leaf") ? [i] : []);
  for (const i of holders.slice(1)) {
    work.builds[i].modules = parts[i].modules = parts[i].modules.filter(n => n !== "Leaf");
    delete parts[i].timingsMs.Leaf;
  }
  assert.throws(() => collect(work,env,parts), /independent build/);
});

test("complete builds for one or two workers and no empty worker at the distribution limit", () => {
  for (const workers of [1,2]) {
    const all = plan(sources,[],workers);
    assert.equal(distribute(all,env,unit,read),all);
  }
  const d = plan(sources,[],1);
  const maximum = d.batches.length;
  const full = distribute(plan(sources,[],maximum),env,unit,read);
  assert.equal(new Set(full.batches.map(t => t.worker)).size,maximum);
  assert.throws(() => distribute(plan(sources,[],4),env,unit,
    p => p === "lean/Left.lean" ? "import Deep" : read(p)), /must follow/);
});
