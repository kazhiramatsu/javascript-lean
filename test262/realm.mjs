import assert from "node:assert/strict";
import { createContext, Script } from "node:vm";

// Parser profiles in this inventory use ASCII identifiers without '$'.
export const isRealmName = name => typeof name === "string" && /^[A-Za-z_]\w*$/.test(name);

// Check local identifiers, error constructors and all intrinsic names.
// Non-enumerable and inherited names count as bindings.
// Check the union of the exact harness combinations used by the profiles.
const bindings = new Script(`(() => {
  const names = [];
  for (let x = this; x !== null; x = Object.getPrototypeOf(x)) {
    names.push(...Object.getOwnPropertyNames(x));
  }
  return names;
})()`);

export function realmInventory(harness) {
  const names = new Set();
  for (const extra of [[], ["compareArray.js"], ["propertyHelper.js"], ["doneprintHandle.js"],
    ["compareArray.js", "propertyHelper.js"], ["doneprintHandle.js", "promiseHelper.js"],
    ["doneprintHandle.js", "asyncHelpers.js"],
    ["doneprintHandle.js", "compareArray.js"], ["doneprintHandle.js", "propertyHelper.js"]]) {
    const async = extra.includes("doneprintHandle.js");
    const ctx = createContext(async ? { report() {}, assertionFailure() {}, print() {} } : {});
    for (const name of ["assert.js", "sta.js", ...extra]) {
      const script = new Script(harness.get(name), { filename: "harness/" + name });
      script.runInContext(ctx, { timeout: 1000 });
    }
    for (const name of bindings.runInContext(ctx, { timeout: 1000 })) {
      if (isRealmName(name)) names.add(name);
    }
  }
  return [...names].sort();
}

export function compareRealmNames(harness, modeled) {
  const actual = realmInventory(harness);
  assert.deepEqual(modeled.toSorted(), actual, "unexpected change in Script globals");
  return actual.length;
}
