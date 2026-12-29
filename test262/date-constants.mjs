import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { writeFileSync } from "node:fs";
import { join } from "node:path";

function checked(harness,helper,pinned) {
  const source = harness.get(helper);
  assert.equal(typeof source,"string",helper);
  assert.equal(createHash("sha256").update(source).digest("hex"),pinned,helper);
  return source;
}

const constants = "dateConstants.js", relative = "assertRelativeDateMs.js";

export function dateConstants(harness) {
  return checked(harness,constants,"f7cafff2ac96601232c801568bb357eff1a515b849211b230e1b16a41bc786ce");
}

export function relativeDate(harness) {
  return checked(harness,relative,"5113bc0c6d87018bb372da7eb589ca5912b0b7664563262169e3336ad96ad3cc");
}

export function stageDateConstants(dir,harness) {
  writeFileSync(join(dir,constants),dateConstants(harness),{flag:"wx"});
}

export function stageRelativeDate(dir,harness) {
  writeFileSync(join(dir,relative),relativeDate(harness),{flag:"wx"});
}
