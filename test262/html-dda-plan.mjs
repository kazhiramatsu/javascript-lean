import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const plans = JSON.parse(readFileSync(new URL("./html-dda.json", import.meta.url), "utf8"));
const base = ["assert.js", "sta.js"];

const profiles = new Set(Object.values(plans).map(plan => plan.profile));

const typedSource = "test/annexB/built-ins/TypedArrayConstructors/from/iterator-method-emulates-undefined.js";
const asyncSource = "test/annexB/language/statements/for-await-of/iterator-close-return-emulates-undefined-throws-when-called.js";
export const htmlDDAAsync = row => row.path === asyncSource;
export const htmlDDATyped = row => row.path === typedSource;

function layout(row) {
  const flags = htmlDDAAsync(row) ? ["async"] : [];
  const includes = htmlDDATyped(row) ? ["testTypedArray.js"] : [];
  const harness = [...base, ...(htmlDDAAsync(row) ? ["doneprintHandle.js"] : []), ...includes];
  assert.deepEqual(row.flags, flags, row.path);
  assert.deepEqual(row.includes, includes, row.path);
  assert.deepEqual(row.modes, ["sloppy", "strict"], row.path);
  assert.deepEqual(row.harness, harness, row.path);
  return harness;
}

export const htmlDDAFor = path => Object.hasOwn(plans,path) ? plans[path].profile : undefined;

export function usesHTMLDDA(row, profile) {
  return profiles.has(profile) || Object.hasOwn(plans, row.path);
}

export function htmlDDAMetadata(row, profile) {
  assert.ok(Object.hasOwn(plans, row.path), "unregistered IsHTMLDDA path");
  assert.equal(profile, plans[row.path].profile, row.path);
  assert.equal(row.sha256, plans[row.path].sha256, row.path);
  assert.equal(row.phase, "positive", row.path);
  assert.ok(row.features.includes("IsHTMLDDA"), row.path);
  layout(row);
}

// Keep the native host tied to explicitly reviewed positive Scripts.
// The repository's existing harness digest check precedes this boundary.
export function validateHTMLDDA(packet) {
  if (packet.action === "probe") {
    assert.deepEqual(packet, { action: "probe" });
    return;
  }
  const { action, row, source, mode, files } = packet;
  assert.equal(action, "run");
  assert.ok(Object.hasOwn(plans, row.path), "unregistered IsHTMLDDA path");
  assert.equal(row.phase, "positive");
  assert.ok(Array.isArray(row.features) && row.features.includes("IsHTMLDDA"));
  assert.ok(row.modes.includes(mode));
  assert.deepEqual(files.map(item => item[0]), layout(row));
  const { sha256, calls } = plans[row.path];
  assert.equal(typeof source, "string");
  assert.equal(row.sha256, sha256);
  assert.equal(createHash("sha256").update(source, "utf8").digest("hex"), sha256, "IsHTMLDDA source changed");
  const { helpers } = JSON.parse(readFileSync(new URL("./source-scripts.json", import.meta.url), "utf8"));
  helpers["testTypedArray.js"] = "5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0";
  for (const [name, text] of files) {
    assert.equal(typeof text, "string");
    assert.equal(createHash("sha256").update(text, "utf8").digest("hex"), helpers[name]);
  }
  assert.equal(calls.length, 3);
  assert.ok(calls.every(n => Number.isSafeInteger(n) && n >= 0));
  return calls;
}
