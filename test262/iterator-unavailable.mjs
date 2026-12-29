import assert from "node:assert/strict";
import { dictionaries } from "./promise-unavailable.mjs";

// The pinned runtimes lack these methods. Only exact reviewed paths may
// enter the proof-only group. The independent manifest must agree in full.
const prefix = "test/built-ins/Iterator/";
const records = new Map();
function register(profile,features,includes,paths) {
  for (const file of paths) {
    const path = prefix + file;
    assert.ok(!records.has(path),path);
    records.set(path,{profile,features,includes});
  }
}

register("iteratorDraftMethods",["Iterator.prototype.join"],["propertyHelper.js"],[
  "prototype/join/descriptor.js",
  "prototype/join/length.js",
  "prototype/join/name.js",
]);
register("iteratorDraftMethods",["joint-iteration"],["propertyHelper.js"],[
  "zip/length.js",
  "zip/name.js",
  "zip/prop-desc.js",
  "zipKeyed/length.js",
  "zipKeyed/name.js",
  "zipKeyed/prop-desc.js",
]);
register("iteratorJoinConstructor",["Iterator.prototype.join","Reflect.construct"],["isConstructor.js"],[
  "prototype/join/not-a-constructor.js",
]);

register("iteratorJoin",["Iterator.prototype.join"],[],[
  "prototype/join/closes-on-contents-coercion-exception.js",
  "prototype/join/closes-on-separator-coercion-exception.js",
  "prototype/join/contents-nullish.js",
  "prototype/join/contents-tostring.js",
  "prototype/join/does-not-close-on-iterator-error.js",
  "prototype/join/does-not-close-on-iterator-exhaustion.js",
  "prototype/join/does-not-close-on-iterator-protocol-violation.js",
  "prototype/join/does-not-close-on-next-getter-error.js",
  "prototype/join/next-lookup-after-separator-tostring.js",
  "prototype/join/receiver-not-object.js",
  "prototype/join/results-empty-separator.js",
  "prototype/join/results-no-separator.js",
  "prototype/join/results-nonempty-separator.js",
  "prototype/join/separator-tostring.js",
]);

register("iteratorZip",["joint-iteration"],[],[
  "zip/suspended-start-iterator-close-calls-next.js",
  "zip/suspended-start-iterator-close-calls-return.js",
  "zipKeyed/suspended-start-iterator-close-calls-next.js",
  "zipKeyed/suspended-start-iterator-close-calls-return.js",
  "zipKeyed/suspended-yield-iterator-close-calls-next.js",
  "zipKeyed/suspended-yield-iterator-close-calls-return.js",
]);
register("iteratorZipArray",["joint-iteration"],["compareArray.js"],[
  "zip/iterator-zip-iteration-iterator-close-abrupt-completion.js",
  "zip/iterator-zip-iteration-iterator-step-value-abrupt-completion.js",
  "zip/iterator-zip-iteration-longest-iterator-close-abrupt-completion.js",
  "zip/iterator-zip-iteration-shortest-iterator-close-abrupt-completion.js",
  "zip/iterator-zip-iteration-strict-checks-remaining-done.js",
  "zip/iterator-zip-iteration-strict-iterator-close-i-is-not-zero-abrupt-completion.js",
  "zip/iterator-zip-iteration-strict-iterator-close-i-is-zero-abrupt-completion.js",
  "zip/iterator-zip-iteration-strict-iterator-step-abrupt-completion.js",
  "zip/suspended-yield-iterator-close-calls-next.js",
  "zip/suspended-yield-iterator-close-calls-return.js",
  "zipKeyed/iterator-zip-iteration-iterator-close-abrupt-completion.js",
  "zipKeyed/iterator-zip-iteration-iterator-step-value-abrupt-completion.js",
  "zipKeyed/iterator-zip-iteration-longest-iterator-close-abrupt-completion.js",
  "zipKeyed/iterator-zip-iteration-shortest-iterator-close-abrupt-completion.js",
  "zipKeyed/iterator-zip-iteration-strict-checks-remaining-done.js",
  "zipKeyed/iterator-zip-iteration-strict-iterator-close-i-is-not-zero-abrupt-completion.js",
  "zipKeyed/iterator-zip-iteration-strict-iterator-close-i-is-zero-abrupt-completion.js",
  "zipKeyed/iterator-zip-iteration-strict-iterator-step-abrupt-completion.js",
]);

register("iteratorZipGate",["joint-iteration"],[],[
  "zip/is-function.js",
  "zip/iterables-primitive.js",
  "zip/iterator-non-iterable.js",
  "zip/non-constructible.js",
  "zip/options-mode.js",
  "zip/options-padding.js",
  "zip/options.js",
  "zip/proto.js",
  "zipKeyed/is-function.js",
  "zipKeyed/iterables-primitive.js",
  "zipKeyed/non-constructible.js",
  "zipKeyed/options-mode.js",
  "zipKeyed/options-padding.js",
  "zipKeyed/options.js",
  "zipKeyed/proto.js",
]);
register("iteratorZipIntrinsic",["joint-iteration"],["wellKnownIntrinsicObjects.js"],[
  "zip/result-is-iterator.js",
  "zipKeyed/result-is-iterator.js",
]);

register("iteratorZipOpen",["joint-iteration"],["compareArray.js"],[
  "zip/iterables-iteration-after-reading-options.js",
  "zip/iterables-iteration-get-iterator-flattenable-abrupt-completion.js",
  "zip/iterables-iteration-iterator-step-value-abrupt-completion.js",
  "zip/padding-iteration-get-iterator-abrupt-completion.js",
  "zip/padding-iteration-iterator-close-abrupt-completion.js",
  "zip/padding-iteration-iterator-step-value-abrupt-completion.js",
  "zipKeyed/iterables-iteration-get-abrupt-completion.js",
  "zipKeyed/iterables-iteration-get-iterator-flattenable-abrupt-completion.js",
  "zipKeyed/iterables-iteration-get-own-property-abrupt-completion.js",
  "zipKeyed/padding-iteration-get-abrupt-completion.js",
]);

register("iteratorZipRows",["joint-iteration"],[],[
  "zipKeyed/result-objects-are-fresh.js",
  "zipKeyed/results-object-from-array.js",
  "zipKeyed/results-object-has-no-undefined-iterables-properties.js",
]);
register("iteratorZipRowsArray",["joint-iteration"],["compareArray.js"],[
  "zip/iterables-containing-string-objects.js",
  "zip/result-arrays-are-fresh.js",
  "zipKeyed/iterables-containing-string-objects.js",
  "zipKeyed/iterables-iteration-deleted.js",
  "zipKeyed/iterables-iteration-enumerable.js",
  "zipKeyed/iterables-iteration-inherited.js",
  "zipKeyed/iterables-iteration-symbol-key.js",
  "zipKeyed/iterables-iteration-undefined.js",
]);
register("iteratorZipRowsProperties",["joint-iteration"],["compareArray.js","propertyHelper.js"],[
  "zipKeyed/results-object-has-default-attributes.js",
]);

register("iteratorZipResult",["joint-iteration"],["compareArray.js"],[
  "zip/iterator-zip-iteration.js",
  "zipKeyed/iterator-zip-iteration.js",
]);

register("iteratorZipProxy",["joint-iteration"],["proxyTrapsHelper.js","compareArray.js"],[
  "zip/iterables-iteration.js",
  "zipKeyed/iterables-iteration-after-reading-options.js",
  "zipKeyed/iterables-iteration.js",
]);

register("iteratorZipPadding",["joint-iteration"],["proxyTrapsHelper.js","compareArray.js"],[
  "zip/padding-iteration.js",
  "zipKeyed/padding-iteration.js",
]);

register("iteratorZipBasic",["joint-iteration"],["compareArray.js","propertyHelper.js","iteratorZipUtils.js"],[
  "zip/basic-longest.js",
  "zip/basic-shortest.js",
  "zip/basic-strict.js",
  "zipKeyed/basic-longest.js",
  "zipKeyed/basic-shortest.js",
  "zipKeyed/basic-strict.js",
]);

// Keep the order in sync with the independently reviewed noDiagnostic list.
for (const [file,profile,features,includes,flags,sha256] of dictionaries) {
  const path = "test/built-ins/Promise/" + file;
  assert.match(file,/^all(?:Settled)?Keyed\/[-a-zA-Z0-9_]+\.js$/);
  assert.ok(features.includes("await-dictionary"),path);
  assert.match(sha256,/^[0-9a-f]{64}$/);
  assert.ok(!records.has(path),path);
  records.set(path,{profile,features,includes,flags,sha256});
}

const profiles = new Set([...records.values()].map(r => r.profile));
export const isProposalProfile = profile => profiles.has(profile);
export const proposalProfile = path => records.get(path)?.profile;
export const proposalPaths = Object.freeze([...records.keys()]);

export function proposalMetadata(row,profile) {
  const rule = records.get(row.path);
  assert.ok(rule,row.path);
  assert.equal(rule.profile,profile,row.path);
  assert.deepEqual([row.phase,row.type],["positive",null],row.path);
  assert.deepEqual(row.features,rule.features,row.path);
  assert.deepEqual(row.includes,rule.includes,row.path);
  const flags = rule.flags ?? [];
  const core = flags.includes("async") ? ["assert.js","sta.js","doneprintHandle.js"] : ["assert.js","sta.js"];
  assert.deepEqual(row.harness,[...core,...rule.includes],row.path);
  assert.deepEqual(row.flags,flags,row.path);
  if (rule.sha256) assert.equal(row.sha256,rule.sha256,row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
}
