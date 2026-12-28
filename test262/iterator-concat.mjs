// ECMA-262 2026 §27.1.3.2.1. The existence of a native concat method
// must be established even in a test expecting a TypeError.
import assert from "node:assert/strict";

const profiles = {
  iteratorConcat: [],
  iteratorConcatSteps: [],
  iteratorConcatShape: [],
  iteratorConcatMeta: ["propertyHelper.js"],
  iteratorConcatSequence: [],
  iteratorConcatArray: ["compareArray.js"],
  iteratorConcatOpen: [],
};

export const concatProfile = profile => Object.hasOwn(profiles,profile);
export const concatPath = path => /^test\/built-ins\/Iterator\/concat\/[^/]+\.js$/.test(path);

export function concatMetadata(row,profile) {
  const { path } = row;
  assert.ok(concatPath(path) && concatProfile(profile),path);
  const helpers = profiles[profile];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],helpers,["assert.js","sta.js",...helpers]],path);
  assert.ok(row.features.includes("iterator-sequencing") &&
    row.features.every(x => x === "iterator-sequencing" || x === "iterator-helpers"),path);
}

export const concatIntrinsics = `(() => {
  const iterator = Object.getOwnPropertyDescriptor(globalThis, "Iterator")?.value;
  if (typeof iterator !== "function" || Object.getPrototypeOf(iterator) !== Function.prototype)
    throw new TypeError("missing local Iterator constructor");
  const concat = Object.getOwnPropertyDescriptor(iterator, "concat")?.value;
  if (typeof concat !== "function" || Object.getPrototypeOf(concat) !== Function.prototype)
    throw new TypeError("missing local Iterator.concat");
  return [iterator, iterator.prototype, concat];
})()`;
