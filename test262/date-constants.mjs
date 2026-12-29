import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { writeFileSync } from "node:fs";
import { join } from "node:path";

const helper = "dateConstants.js";
const pinned = "f7cafff2ac96601232c801568bb357eff1a515b849211b230e1b16a41bc786ce";

export function dateConstants(harness) {
  const source = harness.get(helper);
  assert.equal(typeof source,"string",helper);
  assert.equal(createHash("sha256").update(source).digest("hex"),pinned,helper);
  return source;
}

export function stageDateConstants(dir,harness) {
  writeFileSync(join(dir,helper),dateConstants(harness),{flag:"wx"});
}
