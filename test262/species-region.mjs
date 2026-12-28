import assert from "node:assert/strict";
import { speciesMetadata } from "./typed-species.mjs";

export const regionProfile = "typedSpeciesRegionArgs";
const prefix = "test/built-ins/TypedArray/prototype/subarray/";
const name = "speciesctor-get-species-custom-ctor-invocation.js";
const tests = new Map([
  [prefix + "BigInt/" + name, "444688e8dbe61c98260e1b33c4d2aa252f5ac0394fa02ed16a5cb41247c60c5b"],
  [prefix + name, "8c6e8c658584a6b3db6b288d2c51c494043bd2dd2b638f22e2a23ffb0cdb78ac"],
]);
export const regionPaths = Object.freeze([...tests.keys()]);
export const regionPath = path => tests.has(path);

export function validateRegionArgs(row,profile) {
  assert.equal(profile,regionProfile,row.path);
  assert.ok(regionPath(row.path),row.path);
  assert.equal(row.sha256,tests.get(row.path),row.path);
  speciesMetadata(row,profile);
}
