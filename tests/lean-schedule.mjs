// Each concurrent child is a separate single-threaded Lean process.
// Only the checked-in import list determines which builds may overlap.
import assert from "node:assert/strict";

export function slots(value = 1) {
  const n = Number(value);
  assert.ok(Number.isInteger(n) && n >= 1 && n <= 4 && String(n) === String(value),
    "expected between one and four Lean jobs");
  return n;
}

// All project files use one import per line. A successful compilation
// still requires Lean to resolve every import in a fresh directory.
export function importNames(text) {
  return Array.from(text.matchAll(/^import ([A-Za-z0-9_]+)[ \t]*\r?$/gm), match => match[1]);
}

// The registered projections are shared verbatim with the JSCert replay.
// Keep module lookup deterministic in full workers and focused replays.
export function modelRoot(name) {
  return /^JModel[A-Z]/.test(name) ? "jscert" : "lean";
}

export function modelFile(name) {
  return modelRoot(name) + "/" + name + ".lean";
}

// These roots belong to the model. A missing file here cannot be
// satisfied by Lean's libraries or by the generated ReplayBasis.
export function modelImport(name) {
  return /^(?:Object|Test262|TestNegative|JModel)[A-Z]/.test(name);
}

export function imports(names, source) {
  const index = new Map(names.map((name, i) => [name, i]));
  assert.equal(index.size, names.length, "duplicate Lean module");
  return names.map((name, i) => {
    const deps = new Set();
    for (const dep of importNames(source(name))) {
      if (!index.has(dep)) continue; // external library
      const prior = index.get(dep);
      assert.ok(prior < i, name + " must follow " + dep);
      deps.add(prior);
    }
    return [...deps];
  });
}

// Each edge points to a strictly earlier position. Prefer the longest
// chains to leave independent work for later. Report in declaration
// order even when completion order differs. If a task fails, stop
// launching children and wait for all started jobs before cleanup.
export async function schedule(items, width, execute, { dependencies, commit } = {}) {
  width = slots(width);
  const nodes = items.map((item,index) => ({
    item, index, pending: 0, children: [], depth: 0, done: false,
  }));
  if (dependencies) {
    assert.equal(dependencies.length, nodes.length);
    for (const node of nodes) {
      for (const prior of dependencies[node.index]) {
        assert.ok(Number.isSafeInteger(prior) && prior >= 0 && prior < node.index,
          "invalid Lean dependency");
        nodes[prior].children.push(node);
        node.pending++;
      }
    }
    for (let i = nodes.length - 1; i >= 0; i--) {
      const node = nodes[i];
      for (const child of node.children) node.depth = Math.max(node.depth, child.depth + 1);
    }
  }
  const ready = nodes.filter(node => !node.pending);
  const sort = () => ready.sort((a,b) => a.depth - b.depth || b.index - a.index);
  sort();
  let completed = 0, published = 0, failure;
  const results = Array(items.length);
  await new Promise((resolve, reject) => {
    let running = 0;
    function advance() {
      while (!failure && running < width && ready.length) {
        const node = ready.pop();
        running++;
        Promise.resolve().then(() => execute(node.item, node.index)).then(result => {
          if (failure) return;
          results[node.index] = result;
          node.done = true;
          completed++;
          while (nodes[published]?.done) {
            commit?.(items[published], results[published], published);
            published++;
          }
          const previous = ready.length;
          for (const child of node.children) if (--child.pending === 0) ready.push(child);
          if (ready.length !== previous) sort();
        }).catch(error => {
          failure ??= { error };
        }).finally(() => {
          running--;
          advance();
        });
      }
      if (!running) {
        if (failure) reject(failure.error);
        else resolve();
      }
    }
    advance();
  });
  assert.equal(completed, items.length, "incomplete Lean schedule");
  return results;
}

// Only independent audits and replay batches may use this wrapper.
// A broken import still stops the dependency scheduler. In a preview,
// collect every independent failure before rejecting the entire worker.
export function independentChecks(collect = false, report = message => console.error(message)) {
  const failures = [];
  const requireSuccess = () => {
    if (failures.length) {
      throw new AggregateError(failures, "Failed independent Lean checks (" + failures.length + ")");
    }
  };
  async function run(items, width, execute, { commit, dependencies } = {}) {
    assert.equal(dependencies, undefined, "independent checks cannot depend on other results");
    if (!collect) return schedule(items, width, execute, { commit });
    const outputs = await schedule(items, width, async (item, index) => {
      try { return { result: await execute(item, index) }; }
      catch (error) { return { error }; }
    }, {
      commit(item, entry, index) {
        try {
          if (Object.hasOwn(entry, "error")) throw entry.error;
          commit?.(item, entry.result, index);
        } catch (error) {
          failures.push(error);
          const label = typeof item === "string" ? item : "batch-" + item.offset;
          report("Failed " + label + " — " + String(error?.message ?? error).slice(0, 1500));
        }
      },
    });
    return outputs.map(entry => entry.result);
  }
  return { run, requireSuccess, failed: () => failures.length > 0 };
}
