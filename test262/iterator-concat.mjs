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

export const concatStepPath = "test/built-ins/Iterator/concat/underlying-iterator-not-closed-when-step-throws.js";
export const concatStepMessage = "return is not called on the underlying iterator Expected SameValue(«1», «0») to be true";

export function validateConcatStep(row,profile) {
  concatMetadata(row,profile);
  assert.equal(profile,"iteratorConcatSteps");
  assert.equal(row.path,concatStepPath);
  assert.equal(row.sha256,"0b102669a9fc35b12f9c364d29cecf55196b06109194beed955f7e56d30c199e");
  assert.deepEqual(row.features,["iterator-sequencing"]);
}

// Run isolated examples independently. The upstream source stops at
// its first failed assertion, before it can reach the other three.
export function concatStepCapabilities() {
  if (typeof Iterator !== "function" || typeof Iterator.concat !== "function") return null;
  return ["next","done","value","primitive"].map(site => {
    const sentinel = {};
    function fail() { throw sentinel; }
    const events = [];
    const iter = Iterator.concat({
      [Symbol.iterator]() {
        return {
          next() {
            if (site === "next") fail();
            if (site === "primitive") return null;
            return { get done() { return site === "done" ? fail() : false; }, get value() { fail(); } };
          },
          return() { events.push("return"); return {}; }
        };
      }
    });
    let outcome;
    try { iter.next(); outcome = "normal"; }
    catch (e) { outcome = e === sentinel ? "sentinel" : e.name; }
    return { site, outcome, events, completed:iter.next().done };
  });
}

export function checkConcatStepCases(result) {
  assert.deepEqual(result,["next","done","value","primitive"].map(site => ({
    site, outcome:site === "primitive" ? "TypeError" : "sentinel", events:["return"], completed:true,
  })));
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
