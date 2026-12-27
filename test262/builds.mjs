// Build only the dependencies of each worker's batches, audit files
// and independent observations. No object file crosses a job boundary.
import assert from "node:assert/strict";
import { importNames, imports } from "../tests/lean-schedule.mjs";

// Relative CPU costs in units of one Lean module. Use the 16 worker
// reports from run 52134049893, scaled by each runner's binding replays.
// Coarse buckets keep placement deterministic across machines. No clocks,
// cached results or proof outcomes are inputs to a new run.
const stripe = 800;
const bytesPerModule = 512;
const auditImportWeight = 6;
const rates = new Map();
for (const [rate,profiles] of [
  [1, ["assignment","bindings","blocks","classErrors","control","functions","imports","iterations",
    "moduleErrors","names","properties","regexp","unicodeDeclarations"]],
  [3, ["descriptor","descriptorProperties","arrayCallback","asyncGen","generatorPatternThrow","callbackBranch","compound","classes"]],
  [4, ["binding","asyncBinding","asyncDelegate","asyncForBinding","bindingProperties"]],
  [5, ["classProperties","fieldProperties","arrayEdit"]],
  [6, ["dataViewBytes","asyncSpace"]], [7, ["asyncElements"]], [8, ["asyncClassAll"]],
  [9, ["withScope"]], [18, ["asyncYieldStar"]],
]) for (const profile of profiles) rates.set(profile,rate);

export function batchCost(task) {
  return 2 + (rates.get(task.profile) ?? 2) * task.cases.length;
}

const shared = [
  "test262/Prelude", "test262/NumberStrings", "test262/ByteConversionValues",
  "tests/ObjectCases", "tests/RealmInventory", "tests/IntrinsicInventory",
];

// The checked module list is topological. Test files and replay preludes
// are additional roots. Any missing import still fails in the fresh Lean
// directory, independently of this scheduling optimization.
function dependencies(modules, read) {
  const graph = imports(modules, name => read("lean/" + name + ".lean"));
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
    const load = pool.map(() => 0);
    for (const task of tasks.toSorted((a,b) => batchCost(b) - batchCost(a))) {
      const i = load.indexOf(Math.min(...load));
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
  for (const group of groups.toSorted((a,b) => b.bytes - a.bytes || a.start - b.start)) {
    const roots = deps.files(["tests/" + group.name]);
    for (const state of allocate(states, 2, roots, auditImportWeight)) {
      state.checks.add(group.name);
      state.work += Math.ceil(group.bytes / bytesPerModule);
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
