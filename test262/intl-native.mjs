import assert from "node:assert/strict";

import { intlPluralNotationSite, intlPluralNotationMetadata } from "./intl-plural-notation.mjs";
import { intlPluralPropertiesSite, intlPluralPropertiesMetadata } from "./intl-plural-properties.mjs";
import { intlPluralFrenchSite, intlPluralFrenchMetadata } from "./intl-plural-french.mjs";
import { intlEmptyOptionsMetadata } from "./intl-empty-options.mjs";

// Keep edition-dependent reads separate from the ordinary Intl Scripts.
// A missing getter invocation cannot be treated as evidence of propagation.
export const intlPluralOrderPath = "test/intl402/PluralRules/constructor-option-read-order.js";
export const intlResultOrderPath = "test/intl402/PluralRules/prototype/resolvedOptions/order.js";
export const intlEmptyPluralPath = "test/intl402/PluralRules/default-options-object-prototype.js";
export const intlPluralProfile = p => p === "intlPluralFrench" || p === "intlPluralProperties" || p === "intlPluralNotation" || p === "intlEmptyOptionsPlural" || p === "intlResultOrderNotation" || p === "intlOptionsPlural" || p === "intlOrderObserverPlural";
export const intlPluralPath = "test/intl402/PluralRules/constructor-options-throwing-getters.js";
export const intlGetterOrderPath = "test/intl402/Locale/constructor-getter-order.js";
export const intlVariantsPath = "test/intl402/Locale/constructor-options-variants-invalid.js";
export const intlLocalePath = "test/intl402/Locale/constructor-options-throwing-getters.js";

const localeVariants = new Map([
  ["test/intl402/Locale/constructor-options-variants-valid.js",
    {profile:"intlLocaleVariants",sha256:"3f636ca71f4f6a75e8f818b341707ac17ead7ba0e432c3a12877e3dd1cbdaf07"}],
  ["test/intl402/Locale/getters-grandfathered.js",
    {profile:"intlLocaleVariants",sha256:"ceeed7dae8982cff3e72b1e7dd4a1418f9d2bcea232db883eaf6364a73b7845a"}],
  ["test/intl402/Locale/getters-missing.js",
    {profile:"intlLocaleVariants",sha256:"c2240161788e4a0deffadaff24efc3c43cc031703b4999c9779d5270061ba5e3"}],
  ["test/intl402/Locale/getters.js",
    {profile:"intlLocaleVariantsFull",sha256:"8e0b947b19c9ba9b376341462d97391acd7d570dd7143c4c9fcb9b2a2646a615"}],
]);
export const kernelLocalePaths = Object.freeze([
  intlLocalePath,intlVariantsPath,intlGetterOrderPath,...localeVariants.keys()
]);
const kernelProfiles = new Set(kernelLocalePaths.map(intlOptionRoute));
export const kernelLocale = p => kernelProfiles.has(p);

export function intlOptionRoute(path) {
  if (localeVariants.has(path)) return localeVariants.get(path).profile;
  if (intlPluralNotationSite(path)) return "intlPluralNotation";
  if (intlPluralPropertiesSite(path)) return "intlPluralProperties";
  if (intlPluralFrenchSite(path)) return "intlPluralFrench";
  if (path === intlEmptyPluralPath) return "intlEmptyOptionsPlural";
  if (path === intlResultOrderPath) return "intlResultOrderNotation";
  if (path === intlPluralOrderPath) return "intlOrderObserverPlural";
  if (path === intlPluralPath) return "intlOptionsPlural";
  if (path === intlGetterOrderPath) return "intlLocaleGetterOrder";
  if (path === intlVariantsPath) return "intlLocaleRangeVariants";
  if (path === intlLocalePath) return "intlOptionsLocale";
}

export function intlOptionMetadata(row,profile) {
  const route = intlOptionRoute(row.path);
  assert.ok(route,row.path);
  assert.equal(profile,route,row.path);
  if (localeVariants.has(row.path)) {
    assert.equal(row.sha256,localeVariants.get(row.path).sha256,row.path);
    assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
      ["positive",null,["sloppy","strict"],[],["Intl.Locale"],[],["assert.js","sta.js"]],row.path);
    return;
  }
  if (row.path === intlGetterOrderPath) {
    assert.equal(row.sha256,"ee7935bd44614b4c2095766bfc328b02c28264e04ac036bc6d93223db32b8044",row.path);
    assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
      ["positive",null,["sloppy","strict"],[],["Intl.Locale"],["compareArray.js"],
        ["assert.js","sta.js","compareArray.js"]],row.path);
    return;
  }
  if (intlPluralNotationSite(row.path)) return intlPluralNotationMetadata(row,profile);
  if (intlPluralPropertiesSite(row.path)) return intlPluralPropertiesMetadata(row,profile);
  if (intlPluralFrenchSite(row.path)) return intlPluralFrenchMetadata(row,profile);
  if (row.path === intlEmptyPluralPath) return intlEmptyOptionsMetadata(row,profile);
  if (row.path === intlResultOrderPath) {
    assert.equal(row.sha256,"4a1fdc7882dc039108fdf5c45ed8bed9ab0b78cf5ac58c56b91dd4b29ac1ca58",row.path);
    assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
      ["positive",null,["sloppy","strict"],[],["Intl.NumberFormat-unified"],[],["assert.js","sta.js"]],row.path);
    return;
  }
  if (row.path === intlPluralOrderPath) {
    const helpers = ["compareArray.js","temporalHelpers.js"];
    assert.equal(row.sha256,"6f1c95fa4c37270f9033b0ecd55b6ebdf7b051f137143a75b4b62b31e53e5721",row.path);
    assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
      ["positive",null,["sloppy","strict"],[],["Intl.NumberFormat-v3"],helpers,["assert.js","sta.js",...helpers]],row.path);
    return;
  }
  const variants = row.path === intlVariantsPath;
  const locale = row.path === intlLocalePath;
  assert.equal(row.sha256,variants ? "b2c1b4589959a1c94ab97ab3049489289a649ef9324e021541250063654a991f" : locale
    ? "c2b93ea685d76e9d43a1dc4339b298323d1cf8809e1ddf66e2b9e20d07eab882"
    : "a9c11b9c637581868c2cf4ac978c323942f15ad1ef3f8248f1bdd7273bd18644",row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],variants ? ["Intl.Locale"] : locale ? ["Intl.Locale","Intl.Locale-info"] : [],
      [],["assert.js","sta.js"]],row.path);
}
