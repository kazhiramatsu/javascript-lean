import assert from "node:assert/strict";

// Keep edition-dependent reads separate from the ordinary Intl Scripts.
// A missing getter invocation cannot be treated as evidence of propagation.
export const intlPluralOrderPath = "test/intl402/PluralRules/constructor-option-read-order.js";
export const intlPluralProfile = p => p === "intlOptionsPlural" || p === "intlOrderObserverPlural";
export const intlPluralPath = "test/intl402/PluralRules/constructor-options-throwing-getters.js";
export const intlLocalePath = "test/intl402/Locale/constructor-options-throwing-getters.js";

export function intlOptionRoute(path) {
  if (path === intlPluralOrderPath) return "intlOrderObserverPlural";
  if (path === intlPluralPath) return "intlOptionsPlural";
  if (path === intlLocalePath) return "intlOptionsLocale";
}

export function intlOptionMetadata(row,profile) {
  const route = intlOptionRoute(row.path);
  assert.ok(route,row.path);
  assert.equal(profile,route,row.path);
  if (row.path === intlPluralOrderPath) {
    const helpers = ["compareArray.js","temporalHelpers.js"];
    assert.equal(row.sha256,"6f1c95fa4c37270f9033b0ecd55b6ebdf7b051f137143a75b4b62b31e53e5721",row.path);
    assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
      ["positive",null,["sloppy","strict"],[],["Intl.NumberFormat-v3"],helpers,["assert.js","sta.js",...helpers]],row.path);
    return;
  }
  const locale = row.path === intlLocalePath;
  assert.equal(row.sha256,locale
    ? "c2b93ea685d76e9d43a1dc4339b298323d1cf8809e1ddf66e2b9e20d07eab882"
    : "a9c11b9c637581868c2cf4ac978c323942f15ad1ef3f8248f1bdd7273bd18644",row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],locale ? ["Intl.Locale","Intl.Locale-info"] : [],
      [],["assert.js","sta.js"]],row.path);
}
