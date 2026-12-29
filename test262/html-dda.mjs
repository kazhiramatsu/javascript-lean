import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { htmlDDATyped, needsDirectEval, validateHTMLDDA } from "./html-dda-plan.mjs";

function request(packet) {
  const calls = validateHTMLDDA(packet);
  const child = fileURLToPath(new URL("./html-dda-child.mjs", import.meta.url));
  const argv = needsDirectEval(packet) ? [child] : ["--disallow-code-generation-from-strings", child];
  const result = spawnSync(process.execPath, argv, {
    encoding: "utf8", input: JSON.stringify(packet), timeout: 6500, maxBuffer: 1024 * 1024,
    env: { NODE_OPTIONS: "", LANG: "C" }, killSignal: "SIGKILL",
  });
  if (result.error) throw result.error;
  assert.equal(result.status, 0, result.stderr || result.signal || "IsHTMLDDA subprocess failed");
  const observation = JSON.parse(result.stdout);
  assert.equal(observation.action, packet.action);
  assert.equal(observation.verified, true);
  if (calls) {
    assert.equal(observation.mode, packet.mode);
    assert.equal(observation.path, packet.row.path);
    if (htmlDDATyped(packet.row)) {
      assert.deepEqual(calls, [80, 0, 0]);
      // The child has independently checked the selected factory count.
      assert.ok([80, 90].includes(observation.calls[0]));
      assert.deepEqual(observation.calls.slice(1), [0, 0]);
    } else {
      assert.deepEqual(observation.calls, calls);
    }
  }
  return observation;
}

export function observeHTMLDDA() {
  return request({ action: "probe" });
}

// One fresh process for one approved mode of one pinned Script.
export function runHTMLDDA({ row, source }, harness, mode) {
  const files = row.harness.map(name => [name, harness.get(name)]);
  return request({ action: "run", row, source, files, mode });
}
