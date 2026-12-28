import assert from "node:assert/strict";
import { availableParallelism } from "node:os";
import { Worker } from "node:worker_threads";

// Reserve one core for the controller and its specialized child runtimes.
// Never distribute individual modes of a Script to different isolates.
export function partitionScripts(cases, limit) {
  assert.ok(Number.isInteger(limit) && limit > 0 && limit <= 3, "invalid Script worker count");
  const slices = Array.from({ length: Math.min(limit,cases.length) }, () => []);
  for (const [i,{ row, profile, source }] of cases.entries())
    slices[i % slices.length].push({ row, profile, source });
  return slices;
}

// Compare each completed job with its own assignment. A repeated path,
// reordered modes or partial worker output cannot make up a missing result.
export function checkScriptResults(slice, results) {
  assert.ok(Array.isArray(results) && results.length === slice.length, "incomplete Script results");
  let observations = 0;
  for (const [i,{ row, profile }] of slice.entries()) {
    const expected = [row.path,profile,row.sha256,row.modes,row.modes.length];
    assert.deepEqual(results[i],expected,"unexpected Script result for " + row.path);
    observations += row.modes.length;
  }
  return observations;
}

function runSlice(slice, harness) {
  return new Promise((resolve,reject) => {
    const worker = new Worker(new URL("./script-worker.mjs",import.meta.url), {
      workerData: { slice, harness }
    });
    const replies = [];
    worker.on("message", message => replies.push(message));
    worker.on("messageerror",reject);
    worker.on("error",reject);
    // A posted message is provisional until Node drains the event loop.
    // A late unhandled rejection must also fail the differential gate.
    worker.once("exit", code => {
      if (code !== 0) reject(new Error("Script worker exited with code " + code));
      else if (replies.length !== 1) reject(new Error("expected one Script worker report"));
      else resolve(replies[0]);
    });
  });
}

export async function compareScripts(cases, harness, limit = Math.max(1,Math.min(3,availableParallelism()-1))) {
  const slices = partitionScripts(cases,limit);
  const values = await Promise.all(slices.map(async slice => {
    const { results, ms } = await runSlice(slice,harness);
    assert.ok(Number.isSafeInteger(ms) && ms >= 0);
    return { observations: checkScriptResults(slice, results), ms };
  }));
  return {
    files: cases.length, observations: values.reduce((n,v) => n + v.observations,0),
    workerMs: values.map(v => v.ms)
  };
}
