// Build only the dependencies of each worker's batches, audit files
// and independent observations. No object file crosses a job boundary.
import assert from "node:assert/strict";
import { importNames, imports, modelFile } from "../tests/lean-schedule.mjs";

// Relative CPU costs in units of one Lean module. Runs 52170500390 and
// 52175205621 use the common modules to normalize the measured CPU times.
// Use fixed weights so clocks, cache hits and outcomes are never inputs.
// Calibrated with the 44,621- and 45,410-file receipts. Group medium
// families on fewer workers and strongly prefer already built imports
// when placing the two independent copies of each audit.
const stripe = 3200;
const auditImportWeight = 24;
const rates = new Map();
for (const [rate,profiles] of [
  // Runs 53230047930 and 53238002257 expose large tables, nested
  // callbacks and fold matrices behind very small source counts.
  // Scale by CPU per common module in each run, subtract the two-unit
  // batch charge, then round the per-file estimates. In particular,
  // do not put multiple 100-second reductions on an almost-full worker.
  [0.25, ["asiFlow", "annexMethods", "callerPolicy", "blocks","control","functions","regexp","moduleErrors","unicodeSets"]],
  [0.5, ["mathExact", "syncEvalParams", "assignment","classErrors","iterations","names","numerics","scopes"]],
  [0.75, ["bindings","imports","properties","temporalProperty","temporalGetter",
    "stringForm","intrinsicVerify","keyedBrand"]],
  [1, ["intlProperty", "unicodeDeclarations","intrinsicOwn"]],
  [1.25, ["temporalInvalid", "propertyEscapes","classComputed","constructors","temporalConstructor"]],
  [1.5, ["arrayCallbackFrames","arraySearch","moduleAwait"]],
  [1.75, ["arrayCallback","write"]],
  [2.5, ["asyncDelegate","binary","asyncForWrite","callbackBranch","asyncGen",
    "binding","asyncBinding","asyncForBinding"]],
  [3, ["regExpArray", "temporalDelta", "bindingProperties","defaults","methodTraits"]],
  [3.25, ["arrayEdit"]], [3.5, ["argumentMapProperties"]],
  [4, ["regExpModifier", "privateGeneratorProperties","classProperties","asyncForbidden"]],
  [4.5, ["asyncSpace","dataViewBytes","fieldProperties","typedArrayResize"]], [4.75, ["asyncElements"]],
  [5, ["asyncClassAll", "descriptorRecoveryHelper"]], [6.5, ["withScope"]],
  [7, ["bigIntWidth"]], [9, ["iteratorResizeCallback"]],
  [12, ["dateAppearance","temporalConstructorInfinity"]],
  [15, ["asyncYieldStar"]], [16, ["longLiteral"]],
  [18, ["temporalDurationLimit"]], [20, ["temporalLunarPair"]],
  [24, ["stringLocaleUnicode","iteratorStable","iteratorStableArray","typedRABLocate"]],
  [36, ["iteratorLocate"]], [38, ["stringCase"]],
  [42, ["temporalHalfPoint"]], [60, ["regExpPassage"]],
  [72, ["regExpEscapeParts"]], [104, ["regExpSubclassCallback","mathSqrt"]],
  [176, ["regExpDuckApply"]], [232, ["regExpFoldMatrix"]],
]) for (const profile of profiles) rates.set(profile,rate);

// Calendar tables often fit in a single case despite dozens of
// independent checks. In run 52508718252, the day and boundary groups
// alone consumed 1,555 CPU seconds for 508 kB of source. Static byte
// weights spread these families without consulting any run-time result.
// The dense move and matrix checks need more work per byte than the
// wrapper scripts. Recalibration uses normalized CPU, including the
// successful 45,410-file replay in run 52565610972.
const calendarBytes = new Map([
  ["temporalDay",208], ["temporalBoundary",272], ["temporalSeries",272],
  ["temporalPairDate",176], ["temporalPairTime",176],
  ["temporalPairMonth",192], ["temporalPairZoned",176],
  ["temporalWrap",400],
  ["temporalMatrixDate",144],
  ["temporalMatrixTime",144],
  ["temporalMatrixZoned",144],
  ["temporalMatrixMonth",144],
  ["temporalRows",192], ["temporalDistance",320],
  ["temporalCycle",256],
  ["temporalSpan",256],
  ["temporalYearTable",256], ["temporalFault",256],
  ["temporalFrom",256], ["temporalMoveISO",192], ["temporalMoveDate",192], ["temporalMoveTime",192],
  ["temporalMoveZoned",192], ["temporalMoveMonth",192],
]);

export function batchCost(task) {
  // One long operator script can require dozens of separate kernel
  // reductions. Run 52153219081 used about one module of CPU time per
  // 659 bytes. Use fixed UTF-8 byte weights independent of split hints.
  const weight = calendarBytes.get(task.profile) ??
    (task.profile === "operatorGroups" || task.profile === "operatorSequence" ? 640 : undefined);
  if (weight) {
    return 2 + task.cases.reduce((cost, c) =>
      cost + Math.max(2, Math.ceil(Buffer.byteLength(c.source) / weight)), 0);
  }
  return 2 + (rates.get(task.profile) ?? 2) * task.cases.length;
}

// Imports are charged by the dependency graph. Long axiom lists are cheap
// compared with replaying raw JS controls or async iteration examples.
// This estimate cannot affect which declarations or sources are checked.
export function auditCost(name, source) {
  const body = source.split("\n").filter(s => !/^(?:import |#print axioms )/.test(s)).join("\n");
  const examples = body.match(/:= by kernel_rfl/g)?.length ?? 0;
  const cost = Buffer.byteLength(body) / (body.includes('r#"') ? 384 : 736);
  const perExample = name.startsWith("Test262AsyncFor") ? 1 :
    /^Test262(?:Async|Dynamic|Promise)/.test(name) ? 0 : 1 / 8;
  return Math.max(1, Math.ceil(cost + examples * perExample));
}

const shared = [
  "test262/Prelude", "test262/NumberStrings", "test262/ByteConversionValues",
  "tests/ObjectCases", "tests/RealmInventory", "tests/IntrinsicInventory",
];

// The checked module list is topological. Test files and replay preludes
// are additional roots. Any missing import still fails in the fresh Lean
// directory, independently of this scheduling optimization.
function dependencies(modules, read) {
  const graph = imports(modules, name => read(modelFile(name)));
  const index = new Map(modules.map((name,i) => [name,i]));
  const closure = (roots) => {
    const result = new Set();
    const pending = [...roots];
    while (pending.length) {
      const i = pending.pop();
      if (result.has(i)) continue;
      result.add(i);
      for (const dep of graph[i]) pending.push(dep);
    }
    return result;
  };
  function files(paths) {
    const roots = [];
    for (const path of paths) {
      for (const dep of importNames(read(path + ".lean"))) {
        if (index.has(dep)) roots.push(index.get(dep));
      }
    }
    return closure(roots);
  }
  return { files, closure };
}

function install(state, roots) {
  for (const id of roots) state.modules.add(id);
}

// Weights only guide placement. They neither skip work nor set limits.
// Charge for each missing module on the current worker. For short audits,
// prefer reusing existing imports before evening out the remaining work.
function allocate(states, count, roots, priority, requireBatch = false) {
  for (const state of states) {
    let missing = 0;
    for (const id of roots) if (!state.modules.has(id)) missing++;
    state.cost = state.work + state.modules.size + priority * missing;
  }
  const chosen = states.toSorted((a,b) =>
    (requireBatch && Number(a.active) - Number(b.active)) || a.cost - b.cost || a.id - b.id
  ).slice(0, count);
  for (const state of chosen) install(state, roots);
  return chosen;
}

export function distribute(plan, environment, basis, read) {
  const { workers } = plan;
  const { modules, groups, audit } = environment;
  // The timing and usage receipts both use the basename as the key.
  // Reject collisions before the first compiler process is launched.
  const commands = new Set(modules);
  for (const { name } of groups) {
    assert.ok(!commands.has(name), "duplicate Lean command " + name);
    commands.add(name);
  }
  if (workers <= 2) return plan;
  const deps = dependencies(modules, read);
  const common = deps.files(shared);
  const states = Array.from({ length: workers }, (_, id) => ({
    id, work: 0, active: false, modules: new Set(common), checks: new Set(),
  }));
  const batches = plan.batches.map(task => ({ ...task }));
  const byUnit = new Map();
  for (const task of batches) {
    const unit = basis(task.profile);
    if (!byUnit.has(unit)) byUnit.set(unit, []);
    byUnit.get(unit).push(task);
  }
  // Stripe large families across the pool. Keep small families together
  // so their parsers and heap models need fewer independent rebuilds.
  const families = [...byUnit].map(([unit,tasks]) => ({
    unit, tasks, cost: tasks.reduce((sum,t) => sum + batchCost(t),0),
  })).sort((a,b) => b.cost - a.cost);
  let inactive = workers;
  for (const { unit,tasks,cost } of families) {
    const fill = Math.min(inactive, tasks.length);
    const width = Math.min(workers, tasks.length, Math.max(Math.ceil(cost / stripe),fill));
    const pool = allocate(states, width, deps.files(["test262/" + unit]), 1, true);
    // Each selected worker takes at least one whole batch. Schedule the
    // expensive tasks first, without changing the original replay order.
    const load = pool.map(s => s.work + s.modules.size);
    const sorted = tasks.toSorted((a,b) => batchCost(b) - batchCost(a));
    for (const [j,task] of sorted.entries()) {
      const i = j < pool.length ? j : load.indexOf(Math.min(...load));
      const state = pool[i];
      if (!state.active) inactive--;
      state.active = true;
      task.worker = state.id;
      const weight = batchCost(task);
      state.work += weight;
      load[i] += weight;
    }
  }
  assert.equal(inactive, 0, "empty worker");

  // Allocate both copies at once so they necessarily use distinct workers.
  // Select entire files and retain their original order in the receipt.
  const costs = groups.map(group => ({
    ...group, weight: auditCost(group.name, read("tests/" + group.name + ".lean")),
  }));
  for (const group of costs.sort((a,b) => b.weight - a.weight || a.start - b.start)) {
    const roots = deps.files(["tests/" + group.name]);
    for (const state of allocate(states, 2, roots, auditImportWeight)) {
      state.checks.add(group.name);
      state.work += group.weight;
    }
  }
  // Also build unused leaves and modules currently needed by just one
  // worker. Traverse in reverse so their imports can share these copies.
  for (let i = modules.length - 1; i >= 0; i--) {
    const missing = states.filter(s => !s.modules.has(i));
    const copies = workers - missing.length;
    if (copies < 2) allocate(missing, 2 - copies, deps.closure([i]), 1);
  }
  const builds = states.map(state => {
    const files = groups.filter(group => state.checks.has(group.name));
    return {
      modules: modules.filter((_, i) => state.modules.has(i)),
      checks: files.map(g => g.name),
      audit: files.flatMap(g => audit.slice(g.start,g.end)),
    };
  });
  return { ...plan, batches, builds };
}
