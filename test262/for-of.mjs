import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { observer as forOfAbrupt } from "./for-of-abrupt.mjs";
import { observer as forOfResult } from "./for-of-result.mjs";
import { observer as forOfSuspend } from "./for-of-suspend.mjs";
import { observer as forOfTyped } from "./for-of-typed.mjs";
import { observer as forOfLive } from "./for-of-live.mjs";
import { observer as forOfArguments } from "./for-of-arguments.mjs";
import { observer as forOfArray } from "./for-of-array.mjs";
import { forOfScope, forOfScopeSloppy, forOfScopeEval } from "./for-of-scope.mjs";
import { observer as forOfValues } from "./for-of-values.mjs";
import { observer as forOfAssign } from "./for-of-assign.mjs";
import { observer as forOfClose } from "./for-of-close.mjs";

// These receipts constrain engine observations. Lean parses the original
// body independently and never reads this index or the expected trace.
const observers = { forOfScope, forOfScopeSloppy, forOfScopeEval,
  forOfAbrupt, forOfAssign, forOfValues, forOfArray, forOfArguments, forOfLive, forOfTyped, forOfSuspend, forOfResult, forOfClose };
const index = new Map();
for (const [profile, observer] of Object.entries(observers)) {
  for (const path of observer.paths) {
    assert.ok(!index.has(path),path);
    index.set(path,profile);
  }
}

export const loopProfileFor = path => index.get(path);
export const forOfProfile = profile => Object.hasOwn(observers,profile);

export function forOfMetadata(row,profile) {
  const { path } = row;
  assert.ok(forOfProfile(profile),path);
  assert.equal(loopProfileFor(path),profile,path);
  const spec = observers[profile].get(path);
  assert.equal(row.sha256,spec.sha256,path);
  const sloppy = ["forOfArguments","forOfScopeSloppy","forOfScopeEval"].includes(profile);
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,sloppy ? ["noStrict"] : [],[],sloppy ? ["sloppy"] : ["sloppy","strict"],
      ["assert.js","sta.js"]],path);
  return spec;
}

export function forOfPlan(row,source,profile) {
  const spec = forOfMetadata(row,profile);
  assert.equal(createHash("sha256").update(source).digest("hex"),spec.sha256,row.path);
  const observe = (ctx,mode) => observers[profile].monitor(ctx,row,mode,spec);
  // This fixed Script is the only loop in the index with direct eval.
  // The digest above authenticates its original bytes before this grant.
  observe.strings = profile === "forOfScopeEval" &&
    row.path === "test/language/statements/for-of/scope-head-var-none.js";
  return observe;
}
