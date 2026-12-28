import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { observe, ordinaryScript } from "./check.mjs";
import { sha256 } from "./inventory.mjs";

const start = performance.now();
const { slice, harness } = workerData;
const results = [];
for (const c of slice) {
  const { row, profile, source } = c;
  assert.ok(ordinaryScript(c), "specialized observation required for " + row.path);
  const digest = sha256(source);
  assert.equal(digest,row.sha256,row.path);
  try {
    const count = observe(c,harness);
    results.push([row.path,profile,digest,row.modes,count]);
  } catch (error) {
    throw new Error("Script failed " + profile + " " + row.path + " " + error.message,{ cause: error });
  }
}
parentPort.postMessage({ results, ms: Math.round(performance.now() - start) });
