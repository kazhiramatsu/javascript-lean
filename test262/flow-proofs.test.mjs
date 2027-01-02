import test from "node:test";
import assert from "node:assert/strict";
import { extraTheorems, compositionCoverage, checkCompositionIndex } from "./flow-proofs.mjs";
import { queueCoverage } from "./queue-proofs.mjs";
import { theoremNames } from "./parts.mjs";

import { checkTemplateAudits } from "./check.mjs";

test("every execution or link failure needs one Flow run for each indexed mode", () => {
  for (const [profile, phase, modes] of [
    ["resolution", "resolution", ["module"]], ["moduleRuntime", "runtime", ["module"]],
    ...[["sloppy"], ["strict"], ["raw"], ["sloppy", "strict"]].map(modes => ["runtime", "runtime", modes]),
  ]) {
    const names = [...modes, ...modes.map(m => m + "Run")].map(m => "Case7." + m);
    const row = { profile, phase, modes, path: profile, audit: Object.fromEntries(names.map(n => [n, []])) };
    assert.deepEqual(theoremNames(row, 7, "proofs", profile), names);
    const counted = compositionCoverage([row], []);
    assert.deepEqual(counted.profiles[profile], { files: 1, variants: modes.length });
    assert.throws(() => theoremNames({ ...row, phase: "positive" }, 7, "proofs", profile));
    assert.throws(() => theoremNames(row, 7, "diagnostics", profile));
    for (const wrong of [names.slice(0, -1), names.slice(1), names.toReversed(),
      [...names.slice(0, -1), names.at(-1).replace("Case7", "Case9")]]) {
      const audit = Object.fromEntries(wrong.map(n => [n, []]));
      assert.throws(() => compositionCoverage([{ ...row, audit }], []));
    }
    assert.throws(() => compositionCoverage([{ ...row, audit: {
      ...row.audit, [names.at(-1)]: ["Classical.choice"],
    } }], []));
  }
  for (const modes of [[], ["strict", "sloppy"], ["module"], ["raw", "strict"], ["strict", "strict"]])
    assert.throws(() => theoremNames({ phase: "runtime", modes }, 0, "proofs", "runtime"));
  assert.throws(() => theoremNames({ phase: "resolution", modes: ["module"] }, 0, "proofs", "moduleRuntime"));
});

test("every replay template prints the registered audit in order", () => {
  checkTemplateAudits();
});

test("the tracked Flow table must cover the exact registry before running workers", () => {
  const data = compositionCoverage([], []);
  const rows = Object.entries(data.profiles);
  checkCompositionIndex({ composition: data });
  for (const changed of [rows.slice(1), rows.toReversed(), [...rows, ["extra", rows[0][1]]]]) {
    const profiles = Object.fromEntries(changed);
    assert.throws(() => checkCompositionIndex({ composition: { ...data, profiles } }), /stale Flow profile/);
  }
  const row = rows[0][1];
  row.files = 1;
  row.variants = 2;
  assert.throws(() => checkCompositionIndex({ composition: data }), /stale Flow file/);
  data.files = 1;
  assert.throws(() => checkCompositionIndex({ composition: data }), /stale Flow mode/);
  data.variants = 2;
  checkCompositionIndex({ composition: data });
});

const source = {
  path: "test/built-ins/Array/prototype/map/example.js",
  profile: "arrayCallback", phase: "positive", modes: ["strict", "sloppy"],
  audit: { "Case31.proved": [], "Case31.composed": ["propext"] },
};

test("both kernel judgments refer to the same source in every required mode", () => {
  const rows = [source, { ...source, path: "b", profile: "callbackBranch", modes: ["strict"] },
    { ...source, path: "c", profile: "arrayAccessor" },
    { ...source, path: "d", profile: "functionMetadata" }];
  for (const row of rows) {
    assert.deepEqual(theoremNames(row, 31, "proofs", row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage([...rows, { ...source, profile: "other" }], []);
  assert.equal(totals.files, 4);
  assert.equal(totals.variants, 7);
  assert.deepEqual(totals.profiles.callbackBranch, { files: 1, variants: 1 });
  assert.deepEqual(extraTheorems("asyncHead", false), ["composed", "queue", "reactions"]);
});

test("class, iterator and descriptor scripts preserve statement boundaries", () => {
  const profiles = [
    "heritage", "iteratorPlan", "iteratorStream",
    "iteratorStreamArray", "descriptorView", "descriptorViewHelper",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("iterator dispatch reaches the checked suspension state and stop condition", () => {
  const profiles = [
    "iteratorTrace", "iteratorArguments", "iteratorShape",
    "iteratorNested", "iteratorGuard", "iteratorGuardArray",
    "iteratorAccess", "iteratorAccessArray", "iteratorResume",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Unicode class ownership, expression order and regexp probes have separate machine proofs", () => {
  const profiles = [
    "unicodeDeclarations", "classSets", "numeral",
    "numeralSloppy", "numeralEval",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("arithmetic scripts and intrinsic method actions require replay on the same parsed input", () => {
  const profiles = [
    "mathExact", "methodTraits", "methodReadonly",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("array callbacks, searches, edits and sort retain their source and heap observations", () => {
  const profiles = [
    "arrayThis", "arrayThisSloppy", "arrayPrepare",
    "arrayEffects", "arrayInherited", "arrayZero",
    "arraySparse", "arrayOrder", "arrayBarrierSloppy",
    "arrayDelete", "arrayHolder", "arrayFormals",
    "arrayCreated", "arrayLive", "arrayBrands",
    "arrayEdge", "arrayEdgeCompare", "arrayHost",
    "arrayNeedle", "arrayOffset", "arrayProbesSloppy",
    "arrayIncludes", "arrayIncludesCompare", "arrayAt",
    "arrayCopy", "arrayCopyCompare", "arrayCopyOrder",
    "arrayBorrow", "arrayBorrowCompare", "arrayHook",
    "arrayRangeAbrupt", "arrayCut", "arrayAlphabet",
    "arrayRatings", "arraySortInvalid", "arraySortHooks",
    "arraySortResize", "arraySortPairSloppy", "arraySpliceWrites",
    "arraySpliceWritesLog",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("enumeration, length changes, literal calls and generator bindings require matching executions", () => {
  const profiles = [
    "arraySize", "arraySizeRealm", "arraySizeOrder",
    "arraySizeOrderHints", "arrayLengthRestore", "arrayConfigGuard",
    "generatorAwait", "generatorYieldGlobal", "generatorGoal",
    "generatorGoalIntrinsic", "enumerate", "enumerateCompare",
    "literalMethod", "literalMethodSloppy",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("module receipts bind the same file graph, import order and final observations", () => {
  const profiles = [
    "moduleLocal", "moduleAsyncOrder", "moduleDeferredReject",
    "moduleDeferredThrow", "moduleDeferredMissing", "moduleDeferredJSON",
    "moduleDeferredExotic", "moduleDeferredTag", "moduleDeferredIdentity",
    "moduleDeferredCoordination", "moduleDeferredComponent", "moduleDeferredDelivery",
    "moduleText", "moduleBytes", "moduleSchedule",
    "moduleScheduleCycle", "moduleCache", "moduleAwaitExports",
    "moduleThenExports", "moduleImportFailure", "moduleImportCatch",
    "moduleDfs", "moduleOverlap", "moduleResourceScope",
    "moduleResourceHook", "moduleObject", "moduleShadow",
    "moduleHelper", "moduleNoDone", "moduleDeclaration",
    "moduleCatch", "moduleChain", "moduleDeferredCycle",
    "moduleDeferredCycleAsync", "moduleSourceExport", "moduleSourceRealm",
    "moduleSourceRealmHelper", "moduleJSON", "moduleJSONProperty",
    "moduleAsyncJSON",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("the generator and async VM receives the original source and preserves queue evidence", () => {
  const profiles = [
    "generatorArityNames", "generatorArity", "generatorCaptured",
    "generatorClosed", "generatorFrozen", "generatorFrozenStrict",
    "generatorFormal", "generatorResource", "asyncGeneratorResource",
    "asyncDisposeSurface", "asyncDisposeDescriptor", "asyncDisposeReturn",
    "asyncClose", "asyncForYield", "asyncTicks",
    "asyncHead", "asyncNull", "generatorConstructRealm",
    "generatorConstructRealms", "generatorAsyncFactoryDynamic", "generatorAsyncFactory",
    "generatorAsyncFactoryProperty", "generatorAsyncFactoryIntrinsic", "generatorAsyncFactoryStar",
    "generatorAsyncFactoryRealm", "asyncNamedScopeSloppy", "asyncNamedScopeStrict",
    "namedScopeSloppy", "namedScopeStrict", "asyncYieldFlow",
    "asyncYieldFlowConstructor", "yieldIdentifierSloppy", "asyncYieldIdentifierSloppy",
    "asyncYieldTicks", "asyncYieldMethod", "activationImmediate",
    "asyncActivation", "asyncActivationSloppy", "asyncActivationHelper",
    "generatorFallback", "generatorRealm", "generatorInit",
  ];
  const queued = new Set([
    "asyncHead", "asyncNull", "asyncYieldFlow", "asyncYieldFlowConstructor",
    "asyncYieldIdentifierSloppy", "asyncYieldTicks", "asyncYieldMethod",
  ]);
  for (const profile of profiles) {
    const audit = queued.has(profile)
      ? { ...source.audit, "Case31.queue": [], "Case31.reactions": ["propext"] }
      : source.audit;
    const row = { ...source, profile, audit };
    if (queued.has(profile)) {
      assert.equal(queueCoverage([row], []).native.files, 1);
      for (const key of Object.keys(audit)) {
        const incomplete = { ...audit };
        delete incomplete[key];
        const batch = [{ ...row, audit: incomplete }];
        assert.throws(() => compositionCoverage(batch, []));
        assert.throws(() => queueCoverage(batch, []));
      }
    }
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("array constructors, radix effects, async scripts and module streams use complete observations", () => {
  const profiles = [
    "asyncClassBare", "dynamicInvoke", "dynamicFresh",
    "asyncDynamicReuse", "moduleAsyncReuse", "asyncDynamicOnce",
    "moduleAsyncDynamicOnce", "asyncDynamicOnceScript", "asyncDynamicForAwait",
    "asyncDynamicForAwaitGenerator", "asyncDynamicYieldPair", "asyncDynamicThis",
    "moduleAsyncDynamicMeta", "asyncNativeError", "numberRadix",
    "radixAlphabet", "radixPoison", "asyncInterleaved",
    "asyncOptionalAwait", "arrayOf", "arrayOfHelper",
    "arrayLocked", "arrayLockedStrict", "arrayLockedSloppy",
    "asyncChainAwait", "asyncChainReturn", "arrayHiddenIndex",
    "arrayPrototypeIndex", "arrayWritableProbe", "asyncPrivateCall",
    "asyncRelationBrand", "asyncLiteralSuper", "arrayShorten",
    "async", "dynamicDeferredLeaf", "dynamicDeferredLeafSloppy",
    "asyncDeferredAbrupt",
  ];
  const queued = new Set([
    "asyncOptionalAwait", "asyncChainAwait", "asyncChainReturn",
  ]);
  for (const profile of profiles) {
    const audit = queued.has(profile)
      ? { ...source.audit, "Case31.queue": [], "Case31.reactions": ["propext"] }
      : source.audit;
    const row = { ...source, profile, audit };
    if (queued.has(profile)) {
      assert.equal(queueCoverage([row], []).native.files, 1);
      for (const key of Object.keys(audit)) {
        const incomplete = { ...audit };
        delete incomplete[key];
        const batch = [{ ...row, audit: incomplete }];
        assert.throws(() => compositionCoverage(batch, []));
        assert.throws(() => queueCoverage(batch, []));
      }
    }
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("callee frames, array sequences, import argument effects and async scopes retain their source", () => {
  const profiles = [
    "dynamicArgumentAbrupt", "dynamicIntrinsic", "dynamicYieldStar",
    "asyncFromHelpers", "withMaskSloppy", "asyncWithMaskSloppy",
    "arrayPrimitive", "arraySequence", "arraySequenceConstructor",
    "thisForward", "thisForwardSloppy", "thisNestSloppy",
    "thisNestStrict",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Atomic gates, boundary writes, failed imports and suspended yields keep the source premise", () => {
  const profiles = [
    "yieldRelation", "yieldWith", "yieldOperand",
    "yieldLiteral", "asyncDynamicErrored", "asyncDynamicCoerce",
    "atomicAccessBoth", "atomicAccessHelpers", "atomicAccessTyped",
    "atomicAccess", "atomicWaitGate", "atomicWaitReceiver",
    "atomicWaitReceiverDetach", "arrayBoundary",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Statements, calls, iterators, imports and updates replay the same bytes on Flow", () => {
  const profiles = [
    "iteratorDraftMethods", "iteratorJoinConstructor", "asiCall",
    "asiFlow", "yieldAssignment", "yieldDelegate",
    "update", "asyncDynamicIndirect", "asyncDynamicEval",
    "asyncDynamicUpdate", "asyncDynamicCycle", "arrayIteratorTag",
    "arrayIteratorProperty", "iteratorProps", "iteratorMetadata",
    "iteratorDispose", "iteratorDisposeMetadata", "arrayJoinGrowth",
    "arrayBare",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Accessor, Date, source import, array, wait and iterator clients bind the exact file", () => {
  const profiles = [
    "legacyAccessors", "legacyAccessorsHelper", "dateBrand",
    "iteratorConcat", "iteratorConcatOpen", "iteratorConcatShape",
    "iteratorConcatMeta", "iteratorArrayMeta", "iteratorArrayCtor",
    "iteratorMembers", "iteratorMembersProperties", "iteratorAsyncMeta",
    "iteratorAsyncCtor", "atomicImmediate", "asyncAtomicImmediate",
    "arrayCoercion", "arraySigned", "asyncSourceIndirect",
    "asyncSourceRefusal", "asyncSourceAwait",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Exact numeric scans, property writes, iterator steps and notify clients preserve the original judgment", () => {
  const profiles = [
    "arraySpeciesProperty", "arraySpeciesEditProperty", "memberIdentifier",
    "iteratorConcatSequence", "iteratorConcatArray", "iteratorConcatSteps",
    "numericPrefix", "atomicNotify", "atomicNotifyNaN",
    "asyncAtomicNotify", "asyncAtomicDeadline", "atomicAgent",
    "asyncAtomicAgent", "arrayIntrinsic",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Preserve constructor probes, accessor effects and timer replies on these profiles", () => {
  const profiles = [
    "arraySpeciesProbe", "iteratorBox", "asyncAtomicFast",
    "asyncAtomicExpiry",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Trace disposable stack calls, constructor arguments and both atomic byte orders", () => {
  const profiles = [
    "arraySpeciesCapture", "resourceStack", "asyncAtomicBoundary",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Require ordered indexed powers, joins, computed keys and Iterator.from evidence", () => {
  const profiles = [
    "arrayJoin", "operatorTables", "iteratorFrom",
    "iteratorFromArray", "computedAsync", "computedCoerce",
    "computedNumeric",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Recover descriptor effects and verify URI allocations, labelled control and atomic rechecks", () => {
  const profiles = [
    "arrayLiteral", "iteratorObserver", "labelAwait",
    "labelYield", "labelBreak", "descriptorFlow",
    "descriptorFlowHelper", "descriptorRecoveryHelper", "uriReject",
    "atomicCellTyped", "atomicCell", "atomicReject",
    "atomicRevalidate", "atomicPermit", "atomicCapturedDetach",
    "atomicCaptured", "atomicViews", "atomicStoreViews",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Link any two accepted default-parameter Scripts and retain setter, iterator and worker evidence", () => {
  const profiles = [
    "arraySetter", "syncEvalParams", "iteratorBrand",
    "iteratorProperty", "iteratorLineage", "atomicLockFreeBig",
    "atomicLockFree", "atomicLockFreeStable", "atomicPauseConstructor",
    "atomicPause", "atomicRetry",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("tie newTarget construction, iterator helper cursors and immutable buffer observations to the same accepted source", () => {
  const profiles = [
    "protoRealm", "iteratorInner", "iteratorCounter",
    "iteratorCounterArray", "iteratorLimit", "iteratorLimitArray",
    "typedImmutableBufferBrand", "typedImmutableBufferMethod", "typedImmutableBufferSurface",
    "typedImmutableBufferConstructor", "typedImmutableBufferProtect", "typedImmutableBufferDetach",
    "typedImmutableBufferReentry", "typedImmutableAtomic",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("require exact allocation, numeric conversion, assignment and immutable window proofs for the covered profiles", () => {
  const profiles = [
    "assign", "assignCompare", "numberFormat",
    "iteratorConsumer", "typedImmutableDataView", "typedImmutableBufferCopy",
    "typedImmutableBufferSlice", "typedImmutableBufferSliceDetach",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("thread live date clocks, exact iterator inputs, byte conversions and array assignment through proof clients", () => {
  const profiles = [
    "dateGetter", "iteratorInputs", "uint8Hex",
    "uint8HexArray", "typedImmutableUint8", "typedImmutableBufferConversions",
    "assignArray",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("preserve both Date receivers across arbitrary accepted setter bodies and trace proxy assignment, iterators and codecs", () => {
  const profiles = [
    "dateSetter", "iteratorClosure", "iteratorLazy",
    "uint8Guard", "uint8GuardConstructor", "uint8GuardDetach",
    "uint8Brand", "uint8Encode", "uint8Decode",
    "uint8DecodeArray", "assignProxy", "assignProxyCompare",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("connect generated functions, iterator limits, proxy queries and byte windows to their original scripts", () => {
  const profiles = [
    "typedArrayDirectWrite", "proxyQuery", "proxyQueryArray",
    "typedPredicateDetach", "dynamicFunction", "iteratorLimits",
    "uint8Options", "uint8Factory", "uint8Limit",
    "typedFillCoerce",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("preserve Script completions, direct eval, proxy effects, iterator finalization and typed array transfers", () => {
  const profiles = [
    "proxyUpdate", "proxyUpdateArray", "proxyRemove",
    "proxyRemoveSloppy", "proxyRemoveStrict", "proxyInspect",
    "proxyInspectHelper", "proxyInspectArray", "statementPair",
    "statementPairEval", "iteratorRelease", "iteratorBinding",
    "typedOtherSet", "typedMixedSet",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("closed assertions preserve caller state on the shared machine", () => {
  const profiles = [
    "positive",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("require source-bound name, HTML, constant, proxy, iterator, enumeration and substitution executions", () => {
  const profiles = [
    "annexHtml", "constants", "unicodeBindings",
    "forInOrder", "forInScope", "forInScopeEval",
    "forInHead", "forInHeadSloppy", "forInReturn",
    "forInGuard", "forInEval", "forInAccumulate",
    "templateValues", "templateExpressions", "templateSteps",
    "proxyForward", "proxyNames", "proxyNamesArray",
    "iteratorAdapt", "iteratorLive", "iteratorPass",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("check receiver setup, inherited proxy getters, revocation, iterator cleanup and tagged templates", () => {
  const profiles = [
    "templateCache", "templateCacheCompile", "templateCacheLoop",
    "templateCacheEval", "templateCacheRealm", "templateTags",
    "templateTagsSloppy", "templateTagsStrict", "templateFrozenSloppy",
    "templateFrozenStrict", "templateFrozen", "proxyLineage",
    "proxyDelegate", "proxyDelegateArray", "proxyRevoke",
    "forwardReceiver", "forwardReceiverDynamic", "forwardReceiverSloppy",
    "forwardReceiverDynamicSloppy", "iteratorInnerThrow",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Receiver checks, Proxy order, template calls and JSON context retain both source proofs", () => {
  const profiles = [
    "temporalSurface", "intlSurface", "intlGetter",
    "intlBrand", "templateFlow", "templateTailStrict",
    "accessorSurface", "proxyKeyOrder", "iteratorTrap",
    "jsonDirect", "jsonControlLoop", "jsonMember",
    "jsonCoercion", "jsonReviverOrder", "jsonReviver",
    "jsonLocked", "jsonInherited", "jsonGetter",
    "jsonTrap", "jsonVisibility", "jsonWrapper",
    "jsonSourceScalar", "jsonSourceContainer", "jsonForwardAppend",
    "jsonForwardReplace",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("Relational order, own keys, iterator forwarding and JSON generation carry both file proofs", () => {
  const profiles = [
    "primitiveProto", "primitiveDescriptor", "freshSeal",
    "freshSealDynamic", "relationOrder", "relationOrderSloppy",
    "keyIteration", "keyOperand", "iteratorProxyValue",
    "iteratorRelay", "iteratorRelayNested", "jsonStringify",
    "jsonStringMethods", "jsonStringNumber", "jsonStringEscapes",
    "jsonStringProxy", "jsonStringProxyRealm", "jsonCallback",
    "jsonBigInt", "jsonBigIntRealm", "jsonRaw",
    "jsonRawBrand", "jsonRawShape",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("array clients retain the original verdict and the heap available to a continuation", () => {
  const profiles = [
    "arrayFlat", "arrayFlatCompare", "arrayFlatStrict",
    "arrayFlatSpecies", "arrayFlatSpeciesCompare", "arrayFlatSpeciesProperties",
    "arrayFlatProxy", "arrayFlatLike", "arrayFlatLikeCompare",
    "arrayFlatTyped", "arrayConcatItems", "arrayConcatItemsCompare",
    "arrayConcatItemsSloppy", "arrayConcatProxy", "arrayConcatCreate",
    "arrayConcatCreateProperty", "arrayConcatClass", "arrayConcatAccess",
    "arrayConcatProto", "arrayConcatSparse",
  ];
  for (const profile of profiles) {
    const modes = profile.endsWith("Strict") ? ["strict"] :
      profile.endsWith("Sloppy") ? ["sloppy"] : ["sloppy", "strict"];
    const row = { ...source, profile, modes };
    assert.deepEqual(theoremNames(row, 31, "proofs", profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.deepEqual(compositionCoverage([row], []).profiles[profile],
      { files: 1, variants: modes.length });
    assert.throws(() => compositionCoverage([{ ...row, audit: { "Case31.proved": [] } }], []));
  }
});

test("deletion and variable assignment keep both proofs in every replay lane", () => {
  const profiles = [
    "deleteReference", "deleteOrdinary", "deleteOrdinarySloppy", "deleteOrdinaryStrict",
    "deleteArgs", "deleteArgsSloppy", "deleteScript", "deleteScriptSloppy",
    "deleteFinal", "deleteFinalStrict", "assignmentVariable",
  ];
  for (const profile of profiles) {
    const row = { ...source, profile };
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(profile, true));
    assert.equal(compositionCoverage([row], []).profiles[profile].files, 1);
  }
});

test("apply and Reflect.apply have the same source, flag and modes", () => {
  const profiles = ["applyEffects", "applyEffectsRest"];
  const rows = profiles.map(profile => ({ ...source, path: profile + ".js", profile }));
  for (const row of rows) {
    assert.deepEqual(theoremNames(row, 31, "proofs", row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, 2);
  assert.equal(totals.variants, 4);
});

test("the forwarding vectors retain their single sloppy script mode", () => {
  const profiles = ["functionCallVectors", "functionApplyVectors"];
  const rows = profiles.map(profile => ({ ...source, path: profile + ".js", profile, modes: ["sloppy"] }));
  for (const row of rows)
    assert.deepEqual(theoremNames(row, 31, "proofs", row.profile), Object.keys(row.audit));
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, 2);
  assert.equal(totals.variants, 2);
});

test("bound calls, construction and property observations use both semantics", () => {
  const profiles = [
    "boundInvocation", "boundMetadata", "boundMetadataHelper", "boundSurface", "boundDispatch",
    "boundIntrinsic", "boundNewTarget", "properties", "descriptor", "descriptorProperties",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("the Annex B property tables use the same per-site proof", () => {
  const profiles = [
    "annexMethods", "regExpCompileTraits",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("operator expressions and delegated generator requests preserve the original verdict", () => {
  const profiles = [
    "binary", "binarySloppy", "valueScripts", "binaryEffects", "longLiteral", "operatorSequence",
    "operatorGroups", "asyncDelegate",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("constructors, generator histories and compound writes require a second derivation", () => {
  const profiles = [
    "classProperties", "generatorPatternThrow", "asyncGen", "compound", "compoundPrivate",
    "compoundWrite", "compoundAccess",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("missing compound references preserve the required script mode", () => {
  const profiles = [
    "compoundMissing", "compoundMissingStrict",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("computed class member names and initializer effects use the original source", () => {
  const profiles = [
    "classComputed",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("class construction, decimal keys, fields, built-in traits and Temporal receivers", () => {
  const profiles = [
    "classes", "computedDecimal", "classEval", "temporalProperty", "resourceMetadata",
    "editionMetadata", "atomicsMetadata", "intlProperty", "fieldProperties", "temporalBrand",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("private methods and generator start use one invocation trace", () => {
  const profiles = [
    "privateGenerator", "privateGeneratorProperties",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("private scope traces preserve captures, brands and exceptions", () => {
  const profiles = [
    "privateScope",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("class grammar, construction, Temporal checks and async parameter effects share their scripts", () => {
  const profiles = [
    "classElements", "classForbidden", "classGrammar", "classGrammarProperties",
    "temporalInvalid", "temporalBuiltin", "constructors", "annexConstructors",
    "methodConstructors", "directConstructors", "temporalConstructor", "asyncElements",
    "asyncForWrite", "asyncForWriteProperties", "asyncParams", "generatorParamThrow",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("class identities, calendar statements, asynchronous queues and intrinsic reads preserve the source", () => {
  const profiles = [
    "classFresh", "classFactory", "classFactoryRealm", "classStampLog", "classStamp",
    "computedAbrupt", "computedYield", "temporalFrom", "temporalMoveISO", "temporalMoveDate", "temporalMoveTime",
    "temporalMoveZoned", "temporalMoveMonth", "temporalCycle", "temporalYear", "asyncClassAll",
    "asyncPromiseIter", "asyncReject", "asyncPromiseMethod", "asyncPromiseSequence",
    "intrinsicOwn", "temporalGetter", "intrinsicType",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("class completion, arguments, suspended generators and intrinsic operations share a source", () => {
  const profiles = [
    "classReturn", "classBindings", "classPrivateEval", "argumentCalls", "asyncArgumentCalls",
    "asyncReturned", "asyncYieldStar", "generatorMethod", "intrinsicVerify",
    "intrinsicIntegrity", "intrinsicPresence", "ownCheck", "temporalTypes",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("private elements generators and Temporal checks retain their source-bound judgments", () => {
  const profiles = [
    "classPrivateMembers", "classPrivateShared", "classPrivateFields", "classPrivateBase",
    "asyncForbidden", "functionForbidden", "generatorMetaProperty", "generatorMetaConstructor",
    "generatorMeta", "generatorAsyncMeta", "generatorAsyncMetaDynamic",
    "generatorAsyncMetaProperty", "generatorAsyncMetaDynamicProperty", "temporalAccessor",
    "temporalDelta", "temporalPrecision", "temporalPrecisionCompare", "temporalPrecisionHelper",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("computed methods dynamic module requests and time arguments retain their primary proof", () => {
  const profiles = [
    "classPrivateOrder", "computedOrder", "computedReserved", "computedPower", "computedAccess",
    "asyncDynamic", "asyncMissing", "moduleAsyncDynamic", "asyncSourceReject", "asyncThen",
    "asyncThenGlobal", "moduleAsyncThen", "dynamicDormant", "dynamicClosure",
    "dynamicSourceDormant", "dynamicSourceClosure", "dynamicDeferredDormant",
    "dynamicDeferredClosure", "asyncSourceText", "asyncSourceDynamic", "temporalText",
    "temporalTextHelper", "temporalOptions", "temporalCalendar",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Temporal numeric conversion preserves the allocator at the observed boundary", () => {
  const profiles = [
    "temporalInfinity",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Computed keys, spread, property copying and live module graphs share their executions", () => {
  const profiles = [
    "computedHome", "spread", "superItems", "copy", "copyProperty", "copyCompare", "dynamicLeaf",
    "dynamicLeafSloppy", "dynamicSourceObject", "dynamicSourceObjectSloppy", "moduleLive",
    "moduleNamespace", "moduleGlobal", "moduleNames", "moduleBindings", "moduleHashbang",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Computed super properties, module metadata and calendar tables follow the original program", () => {
  const profiles = [
    "superCopy", "superProperty", "superCompare", "moduleMeta", "temporalMatrixDate",
    "temporalMatrixTime", "temporalMatrixZoned", "temporalMatrixMonth",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("host limits, module order, failed imports and rejected promises require two diagnostic proofs", () => {
  for (const profile of [
    "promiseTailRejected",
    "promiseTailAsyncRejected",
    "promiseIdentityRejected",
    "promiseFlowRejected",
    "promiseStaticRejected",
    "dynamicDiagnostic",
    "dynamicDiagnosticSloppy",
    "moduleOrderEdition",
    "bufferLimit",
  ]) {
    const row = { ...source, profile, audit: { "Case31.diagnostic": [], "Case31.composed": ["propext"] } };
    assert.deepEqual(theoremNames(row, 31, "diagnostics", profile), Object.keys(row.audit));
    assert.throws(() => theoremNames(row, 31, "proofs", profile));
    assert.deepEqual(compositionCoverage([], [row]), compositionCoverage([], []));
    assert.throws(() => compositionCoverage([row], []));
    assert.throws(() => compositionCoverage([], [row,row]));
    assert.throws(() => compositionCoverage([], [{ ...row, audit: source.audit }]));
    assert.throws(() => compositionCoverage([], [{ ...row, audit: { "Case31.diagnostic": [] } }]));
    assert.throws(() => compositionCoverage([], [{ ...row, audit: {
      "Case31.diagnostic": [], "Case31.composed": ["Quot.sound"],
    } }]));
  }
});

test("Dynamic import operands share the same dependency graph and resumes", () => {
  const profiles = [
    "asyncDynamicArgument", "asyncDynamicArgumentSloppy",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Calendar boundaries retain both loop directions and the final state", () => {
  const profiles = [
    "temporalBoundary",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("A super method invocation preserves the computed base and receiver", () => {
  const profiles = [
    "superMethod",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("class failures, import options and calendar ranges require composed runs", () => {
  const profiles = [
    "superErrors", "superErrorsSloppy", "superErrorsStrict", "superCalls", "superCallsRealm",
    "classSuper", "dynamicOptionAbrupt", "asyncDynamicOptionFault", "asyncDynamicOptionLoad",
    "asyncDynamicOptionLoadSloppy", "dynamicOptionOrder", "temporalDistance", "temporalWrap",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("async spread covers expression effects, request ordering and final observation", () => {
  const profiles = [
    "asyncSpread", "asyncSpreadCompare",
  ];
  const rows = profiles.map(profile => ({
    ...source, profile, path: profile + ".js",
    audit: { ...source.audit, "Case31.queue": [], "Case31.reactions": ["propext"] },
  }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
    for (const key of Object.keys(row.audit)) {
      const audit = { ...row.audit };
      delete audit[key];
      assert.throws(() => compositionCoverage([{ ...row, audit }], []));
      assert.throws(() => queueCoverage([{ ...row, audit }], []));
      const corrupt = { ...row.audit, [key]: ["Quot.sound"] };
      assert.throws(() => compositionCoverage([{ ...row, audit: corrupt }], []));
      assert.throws(() => queueCoverage([{ ...row, audit: corrupt }], []));
    }
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
  const queue = queueCoverage(rows, []);
  for (const group of [queue.native, queue.reactions])
    assert.deepEqual(group, { files: profiles.length, variants: 2 * profiles.length });
});

test("async generator request queues preserve the observed history", () => {
  const profiles = [
    "asyncGeneratorQueue",
  ];
  const rows = profiles.map(profile => ({
    ...source, profile, path: profile + ".js",
    audit: { ...source.audit, "Case31.queue": [], "Case31.reactions": ["propext"] },
  }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
    for (const key of Object.keys(row.audit)) {
      const audit = { ...row.audit };
      delete audit[key];
      assert.throws(() => compositionCoverage([{ ...row, audit }], []));
      assert.throws(() => queueCoverage([{ ...row, audit }], []));
      const corrupt = { ...row.audit, [key]: ["Quot.sound"] };
      assert.throws(() => compositionCoverage([{ ...row, audit: corrupt }], []));
      assert.throws(() => queueCoverage([{ ...row, audit: corrupt }], []));
    }
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
  const queue = queueCoverage(rows, []);
  for (const group of [queue.native, queue.reactions])
    assert.deepEqual(group, { files: profiles.length, variants: 2 * profiles.length });
});

test("async generator requests and incompatible receivers retain queue observations", () => {
  const profiles = [
    "asyncGeneratorRequests", "asyncGeneratorAwaitRequests", "asyncGeneratorBrand",
  ];
  const rows = profiles.map(profile => ({
    ...source, profile, path: profile + ".js",
    audit: { ...source.audit, "Case31.queue": [], "Case31.reactions": ["propext"] },
  }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
    for (const key of Object.keys(row.audit)) {
      const audit = { ...row.audit };
      delete audit[key];
      assert.throws(() => compositionCoverage([{ ...row, audit }], []));
      assert.throws(() => queueCoverage([{ ...row, audit }], []));
      const corrupt = { ...row.audit, [key]: ["Quot.sound"] };
      assert.throws(() => compositionCoverage([{ ...row, audit: corrupt }], []));
      assert.throws(() => queueCoverage([{ ...row, audit: corrupt }], []));
    }
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
  const queue = queueCoverage(rows, []);
  for (const group of [queue.native, queue.reactions])
    assert.deepEqual(group, { files: profiles.length, variants: 2 * profiles.length });
});

test("suspended spread and calendar differences preserve each source checkpoint", () => {
  const profiles = [
    "yieldSpread", "yieldSpreadCompare", "temporalPairDate", "temporalPairTime",
    "temporalPairMonth", "temporalPairZoned",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("class declarations, Temporal updates and module jobs require composition", () => {
  const profiles = [
    "classDefault", "classExtends", "classOverride", "classStatic", "classSchedule", "classAsi",
    "classStaticOrder", "classScheduleProperties", "temporalDay", "temporalMerge",
    "temporalChain", "temporalStringPrecision", "asyncSpace", "asyncSpaceSloppy",
    "asyncSpaceStrict", "moduleAsyncSpace", "moduleDeferred", "moduleDeferredPrivate", "moduleDeferredAsync",
    "moduleDeferredOrder", "moduleDeferredSyntax",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("return protocol getter effects require both composition and the return protocol", () => {
  const profiles = [
    "asyncGeneratorGetter",
  ];
  const rows = profiles.map(profile => ({
    ...source, profile, path: profile + ".js",
    audit: { ...source.audit, "Case31.returnProtocol": ["propext"] },
  }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
    for (const key of Object.keys(row.audit)) {
      const audit = { ...row.audit };
      delete audit[key];
      assert.throws(() => compositionCoverage([{ ...row, audit }], []));
      assert.throws(() => queueCoverage([{ ...row, audit }], []));
      const corrupt = { ...row.audit, [key]: ["Quot.sound"] };
      assert.throws(() => compositionCoverage([{ ...row, audit: corrupt }], []));
      assert.throws(() => queueCoverage([{ ...row, audit: corrupt }], []));
    }
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
  const queue = queueCoverage(rows, []);
  assert.deepEqual(queue.returnProtocol, { files: profiles.length, variants: 2 * profiles.length });
});

test("generator reentry and invalid constructions require both queue theorems", () => {
  const profiles = [
    "asyncGeneratorConstruct", "asyncGeneratorReentry", "generatorSyncPromise",
  ];
  const rows = profiles.map(profile => ({
    ...source, profile, path: profile + ".js",
    audit: { ...source.audit, "Case31.queue": [], "Case31.reactions": ["propext"] },
  }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
    for (const key of Object.keys(row.audit)) {
      const audit = { ...row.audit };
      delete audit[key];
      assert.throws(() => compositionCoverage([{ ...row, audit }], []));
      assert.throws(() => queueCoverage([{ ...row, audit }], []));
      const corrupt = { ...row.audit, [key]: ["Quot.sound"] };
      assert.throws(() => compositionCoverage([{ ...row, audit: corrupt }], []));
      assert.throws(() => queueCoverage([{ ...row, audit: corrupt }], []));
    }
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
  const queue = queueCoverage(rows, []);
  for (const group of [queue.native, queue.reactions])
    assert.deepEqual(group, { files: profiles.length, variants: 2 * profiles.length });
});

test("class fields, calendars and promise jobs require a source-matched composed trace", () => {
  const profiles = [
    "classFieldKeys", "classFieldKeysLog", "classFieldValue", "classSpecial",
    "classSpecialProperties", "classShape", "superKey", "superUnbound", "temporalStringOption",
    "temporalDurationReject", "temporalRecord", "temporalRecordHelper", "promiseCallable",
    "promiseCallableConstructor", "promiseCallableProperty", "promiseBarrier",
    "promiseBarrierHelper", "promiseExecutor", "promiseTry", "promiseStatic", "asyncPromiseTry",
    "asyncPromiseOrder", "asyncPromiseTryArgs", "asyncPromiseOrderCompare",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("class access, object boxing, promise inputs and calendar spans carry composed receipts", () => {
  const profiles = [
    "classAccessorKeys", "superPoison", "proxyOrigin", "proxyOriginRealm", "objectBox",
    "asyncPromiseInputs", "asyncPromiseInputsHelper", "asyncPromiseMixed",
    "asyncPromiseMixedHelper", "asyncPromiseDispatch", "temporalSpanSeries",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("creation, inherited properties, temporal shifts and promise notifications carry ordered executions", () => {
  const profiles = [
    "objectCreate", "objectLineage", "promiseFlow", "asyncPromiseInvoke", "asyncPromiseResolve",
    "asyncPromiseResolveHelper", "asyncPromiseReaction", "asyncPromiseReactionHelper",
    "temporalShiftSeries",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("duration operands preserve allocation positions and helper modes", () => {
  const profiles = [
    "temporalDurationOperand", "temporalDurationOperandHelper",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("composed creation, proxy interactions, promise capabilities and duration text bind both modes", () => {
  const profiles = [
    "objectCreateTail", "objectCreateHelper", "proxyEffects", "asyncPromiseCapability",
    "asyncPromiseFinally", "asyncPromiseFinallyConstructor", "asyncPromisePrototype",
    "temporalDurationString", "temporalDurationStringHelper",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("composed tags, species and subclass behavior retain the lexical binding", () => {
  const profiles = [
    "objectTag", "promiseLift", "promiseLiftConstructor", "promiseSurface",
    "promiseSurfaceHelper", "promiseSurfaceConstructor", "temporalSubclass",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("literal checks, proxy creation, promise identity and repeated month queries share the parsed source", () => {
  const profiles = [
    "objectLiteralProperties", "objectLiteral", "proxyCreate", "proxyCreateConstructor",
    "proxyCreateProperty", "promiseBirth", "promiseFollow", "promiseIdentity", "temporalMonth",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("reflection and calendar requests retain their effects through the last checkpoint", () => {
  const profiles = [
    "proxyPrototype", "reflectAbrupt", "promiseTail", "temporalCalendarInput",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("method receivers, resumptions, parameter evaluation and future calendar calls retain source proofs", () => {
  const profiles = [
    "boxedMethod", "generatorControl", "asyncEvalParams", "generatorEvalParams",
    "temporalFuture",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("default bindings, thenable assimilation and time zones preserve transitions", () => {
  const profiles = [
    "defaults", "objectDefaults", "asyncThenable", "asyncThenableHelper", "temporalZone",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("mapped arguments, default bindings, await events and time-zone transfers retain both proofs", () => {
  const profiles = [
    "argumentMap", "argumentMapProperties", "argumentDefaults", "moduleAsync",
    "temporalTransfer",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("descriptor probes, async graphs and zone bags preserve observations and state", () => {
  const profiles = [
    "argumentProbes", "argumentProbesProperties", "argumentContexts",
    "argumentContextsProperties", "moduleAsyncTicks", "moduleAsyncLoop", "moduleAsyncTree",
    "temporalZoneBag",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("escaped arguments, receiver calls, await suspension and increment option effects compose", () => {
  const profiles = [
    "argumentEscape", "reflectData", "reflectDataHelper", "reflectDataCompare", "moduleAwait",
    "moduleAsyncKeys", "temporalIncrement",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("proxy trap calls, async-from-sync jobs and Temporal parameter bindings preserve their traces", () => {
  const profiles = [
    "proxyCall", "proxyCallHelper", "asyncFromSync", "syncAdapterPromise", "temporalParameters",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("with bindings, symbol registries, async iterator closure and Temporal comparison traces", () => {
  const profiles = [
    "proxyWith", "proxyWithLog", "proxyWithProperty", "symbolRealm", "symbolRegistry",
    "symbolRegistryRealm", "asyncIteratorReject", "asyncIteratorClose", "asyncIteratorWait",
    "temporalNumeric",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Symbol receivers, Array.fromAsync and Temporal error paths carry operational traces", () => {
  const profiles = [
    "symbolMethod", "asyncIteratorThenable", "asyncIteratorThenableValues",
    "asyncIteratorFinally", "asyncIteratorCopy", "asyncIteratorCopyValues",
    "asyncIteratorObserve", "temporalWrong",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("continuous chains, array search, and async array construction keep the invocation trace", () => {
  const profiles = [
    "chainFlow", "arraySearch", "asyncIteratorIsolation", "asyncIteratorMap",
    "asyncIteratorMapCounter", "asyncIteratorMapValues", "asyncIteratorConstruct",
    "asyncIteratorConstructValues",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("search getter effects, DataView access and async callback receivers retain both exits", () => {
  const profiles = [
    "searchEffects", "dataViewRange", "dataViewDetach", "dataViewBytes", "asyncIteratorThis",
    "asyncIteratorThisSloppy", "asyncIteratorThisStrict",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("array mutation, shared loads, brand checks and iterator sequencing preserve complete scripts", () => {
  const profiles = [
    "arrayEdit", "dataViewShared", "dataViewBrand", "typedArrayBrand", "asyncIteratorTwin",
    "asyncIteratorNames", "asyncIteratorProxy",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Unicode property calls and typed locations carry both the selected source and observations", () => {
  const profiles = [
    "propertyEscapes", "typedArrayProperty", "typedArrayPropertyReverse",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("callback frames, inherited reads and typed prototype visits preserve the actual receiver", () => {
  const profiles = [
    "arrayCallbackFrames", "inheritedCallback", "typedArrayInheritance",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("range changes, array length and typed buffer construction preserve operation order", () => {
  const profiles = [
    "arrayRange", "arrayRangeCompare", "arrayScript", "typedCtorBuffer", "typedCtorDetach",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("function forwarding, typed callback receivers and length checks retain the runtime frame", () => {
  const profiles = [
    "arrayForward", "typedCallback", "typedCallbackThisSloppy", "typedCallbackThisStrict",
    "typedArrayOrdinary", "typedArrayOrdinaryDetach", "typedCallbackExtra",
    "typedCallbackLength",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("typed array initialization, search, mutation and detachment preserve callback order", () => {
  const profiles = [
    "typedCallbackGate", "typedCallbackCount", "typedSearch", "typedSearchDetach",
    "typedCallbackChange", "typedCallbackDetach", "typedCallbackPredicate", "typedSearchNaN",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("array species and typed stores preserve constructor, indexed access and detach effects", () => {
  const profiles = [
    "arraySpeciesEdit", "arraySpeciesEditRealm", "typedArrayIndex", "typedArrayIndexDetach",
    "typedArrayUpdate", "typedArrayDetach",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("species callbacks and typed changes preserve snapshots, refusal and execution modes", () => {
  const profiles = [
    "arraySpecies", "arraySpeciesRealm", "typedArrayUpdateDetach", "typedArrayDelete",
    "typedArrayDeleteDetach", "typedArrayDeleteStrict", "typedArrayDeleteSloppy",
    "typedArrayResize",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("sorting, cross-realm indexed writes and buffer access retain their execution states", () => {
  const profiles = [
    "arraySort", "arraySortCompare", "typedArrayIndexRealm", "bufferSlots", "bufferSlotsDetach",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("concat, typed species and DataView construction pass through source and effect checks", () => {
  const profiles = [
    "arrayConcat", "arrayConcatCompare", "dataViewDirect", "typedSpeciesGate",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("DataView construction, resizing and inherited species preserve the original mode and host", () => {
  const profiles = [
    "dataViewConstruct", "dataViewConstructDetach", "dataViewResize", "typedSpeciesDefault",
    "typedSpeciesInherited", "arrayShadow",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("array brands, typed species bounds and buffer installation require complete traces", () => {
  const profiles = [
    "isArrayScript", "typedSpeciesResize", "typedSpeciesDestination", "bufferBuild",
    "bufferIndex", "bufferTarget", "bufferTargetEmpty",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("species construction and buffer retries retain callback arguments and the first difference", () => {
  const profiles = [
    "typedSpeciesRegionArgs", "typedSpeciesCount", "typedSpeciesIdentity", "bufferAttempt",
    "bufferAttemptDetach", "bufferSpecies",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("regular expression matches and buffer ranges keep the original heap observations", () => {
  const profiles = [
    "bufferSlice", "bufferMove", "regExpArray",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("typed construction, view checks and caught regular expression errors retain the selected helper", () => {
  const profiles = [
    "typedArrayConstructor", "typedArrayConcrete", "typedArrayConcreteProperty",
    "typedArrayConcreteConstructor", "bufferView", "bufferViewTyped", "bufferResize",
    "bufferUnbound", "regExpContext", "regExpModeError", "regExpInvalid",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("keyed collections, typed byte conversions and scoped regular expression flags keep every observation", () => {
  const profiles = [
    "keyedBrand", "keyedTable", "typedArrayBigConversion", "typedArrayConversion",
    "regExpModifier", "regExpModifierParts",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("exact string lengths, constructor realms and keyed records preserve lookup order", () => {
  const profiles = [
    "keyedRecord", "typedCtorNew", "typedCtorProto", "typedCtorRealm", "stringSearch",
    "stringSearchUnits", "stringPosition", "stringSplit", "stringForm",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("set combination, receiver lookup and actual typed copies retain the first failure and final heap", () => {
  const profiles = [
    "keyedCombine", "keyedCombineArray", "keyedRequest", "keyedRequestStrict", "stringCalls",
    "regExpLiteral", "regExpCursor", "typedCtorCopy", "typedCtorIndex",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Keyed insertion and shape, regular expression flags and typed iterables", () => {
  const profiles = [
    "keyedInsert", "keyedInsertProperties", "keyedInsertConstructors", "keyedShape",
    "keyedShapeProperties", "keyedShapeConstructors", "regexpFlagAccess", "regexpFlagDescriptor",
    "regexpFlagProperty", "regexpFlagWrite", "typedCtorObject", "typedCtorPop",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Keyed iteration, regular expression and string calls, typed constructors and static entry", () => {
  const profiles = [
    "keyedEach", "keyedEachSloppy", "keyedEachStrict", "keyedIterator", "keyedResume",
    "keyedResumeMetadata", "regexpFlags", "regexpFlagRealm", "stringBuild", "typedCtorBacked",
    "typedCtorSubclass", "typedStaticGate",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Map and set construction, typed static mapping, code units and pattern execution", () => {
  const profiles = [
    "keyedConstructor", "keyedAdder", "keyedAdderArray", "keyedLike", "keyedLikeArray",
    "stringUnits", "regExpCompare", "regExpBorrow", "regExpGuard", "typedStaticValues",
    "typedStaticMap", "typedStaticMapStrict", "typedStaticMapSloppy",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Live collection effects and grouping, pattern compilation, string split order and typed array sources", () => {
  const profiles = [
    "keyedEffects", "keyedEffectsArray", "keyedGroup", "keyedGroupArray", "keyedGroupStrict",
    "regExpFold", "regExpLine", "stringSplitOrder", "typedStaticCustom", "typedStaticAbrupt",
    "typedInput", "typedInputCells", "typedInputHooks", "typedInputBig", "typedInputWidth",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Key validation, pattern identity and typed transfer use full observations", () => {
  const profiles = [
    "keyedValid", "keyedValidNaN", "keyedExtras", "keyedExtrasArray", "keyedExtrasDynamic",
    "regExpCoercion", "regExpBuilt", "regExpIdentity", "regExpCopy", "typedFromDetach",
    "typedFromShrink", "typedOfEdit", "typedFromTruncate", "typedSetGate", "typedSetDetach",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("DataView conversions, Unicode casing and typed transfers preserve the complete observation", () => {
  const profiles = [
    "dataViewAccess", "dataViewAccessProperties", "dataViewConversion", "dataViewPrimitive",
    "dataViewHelpers", "dataViewHelpersProperty", "dataViewHelpersDetach", "bufferMeta",
    "bufferMetaProperties", "stringCaseLegacy", "stringLocaleLegacy", "stringCase",
    "stringGuard", "stringEntrance", "stringCreation", "typedSetEffects", "typedSetLate",
    "typedSetPayload", "typedSetTables",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Annex B scopes, raw string effects, code units and typed transfers replay their effects", () => {
  const profiles = [
    "annexEval", "annexConflict", "annexBarrier", "annexBinding", "stringRaw", "stringRawGetter",
    "stringRawAssign", "stringCodes", "stringCodeUnits", "stringCodeZero", "stringCodeAlias",
    "stringCodeHooks", "stringCodeGetter", "typedSetSlots", "typedSetPrimitive",
    "typedSetBigInt", "typedSetWidth", "typedSetContent", "typedSetOffset", "typedSetCoerce",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Annex B scripts, regular expression replacement and resized transfers preserve the full computation", () => {
  const profiles = [
    "annexScript", "annexGlobal", "annexProperty", "annexParameter", "annexClosure",
    "annexOverwrite", "annexCapture", "stringRegExp", "regExpSubstitution", "regExpResult",
    "regExpQuery", "regExpMatches", "typedSetResize", "typedSetCastResize", "typedSetRetry",
    "typedSetSameResize",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Annex B local declarations and dynamic script execution, regular expression callbacks and observable string operations, typed array ranges and windows", () => {
  const profiles = [
    "annexLocal", "annexCollision", "annexRealm", "evalErrors", "evalResult", "regExpCustom",
    "regExpNamed", "stringExpression", "stringAbrupt", "stringConcat", "stringBorrowed",
    "stringConcatEffect", "stringGetter", "typedRange", "typedRangeGate", "typedRangeFill",
    "typedRangeDetach", "typedRangeReturn", "typedWindow", "typedWindowGate", "typedWindowSizes",
    "typedWindowAlias",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Nested evaluation, two-phase pattern checks and observable copies preserve each source obligation", () => {
  const profiles = [
    "evalSyntax", "evalStrictness", "evalStrictnessSloppy", "evalStrictnessStrict", "evalScopes",
    "evalScopesSloppy", "evalScopesStrict", "evalPreflight", "evalPreflightSloppy",
    "evalPreflightStrict", "annexNested", "stringPatternSearch", "stringPatternMatch",
    "stringPatternCursor", "stringPatternTemplate", "stringPatternCallback",
    "typedWindowAliasValues", "typedJoin", "typedJoinDetach", "typedJoinGrowth", "typedJoinOnce",
    "typedWindowDiff", "typedSliceDetach", "typedSubDetach", "typedSliceAlias", "typedSliceCast",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("eval bindings, pattern callbacks and locale invocations retain their source proofs", () => {
  const profiles = [
    "evalGlobal", "evalGlobalMulti", "evalGlobalSloppy", "evalGlobalMultiSloppy",
    "evalCellsSloppy", "evalVisibility", "evalVisibilitySloppy", "evalVisibilityStrict",
    "evalMeta", "stringPatternObject", "stringReplace", "stringPatternBorrow",
    "stringPatternPair", "stringPatternDirect", "stringPatternOrder", "typedInternal",
    "typedLocale", "typedLocaleFormat", "typedLocaleTag", "typedLocaleCapture",
    "arrayLocaleArgs", "objectLocale", "objectLocaleHelper", "objectLocaleStrict",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("lexical environments, regular expression results and typed property access compose", () => {
  const profiles = [
    "evalLexical", "lexicalInit", "lexicalSwitch", "evalDefaultSloppy", "asyncEvalDefaultSloppy",
    "lexicalShadow", "regExpDirectional", "regExpDirectionalVar", "regExpParts", "typedIterCore",
    "typedIterPair", "typedGetter", "typedOwnKeys", "typedOwnResize", "typedHas",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("sloppy with environments, eval, regex split and indexed properties carry complete traces", () => {
  const profiles = [
    "withScope", "withScopeTail", "lexicalCapture", "lexicalDynamic", "lexicalDynamicStrict",
    "lexicalDirectSloppy", "lexicalNamesSloppy", "lexicalFor", "regExpSplitDynamic", "arrayHas",
    "typedOwnDetach", "typedOwnInfinity",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("classic loops, regular expression traversal and typed property definitions compose completely", () => {
  const profiles = [
    "classicFor", "lexicalUpdate", "classicForLabel", "classicForTrap", "classicForDeep",
    "classicForDeepSloppy", "classicForUpdate", "regExpItems", "regExpCharacterClasses",
    "regExpDelimiter", "typedDefineOrdinary", "typedDefineNumeric", "typedDefineClosed",
    "typedDefineResize",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("iteration bindings, matching hooks and resize observations preserve execution", () => {
  const profiles = [
    "classicForEmpty", "classicForCells", "classicForCellsEval", "classicForInEval",
    "classicForEval", "regExpCallback", "regExpAttributes", "regExpReplaceState",
    "regExpMatchError", "typedFreeze", "typedDefineSeries", "typedViewLength", "iteratorResize",
    "typedRABIterator",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Compose iteration targets, RegExp species and resize callbacks", () => {
  const profiles = [
    "classicForCount", "classicForContinue", "classicForLet", "forOfScope", "forOfScopeSloppy",
    "forOfScopeEval", "regExpSplitSpecies", "stringFlags", "stringPoison",
    "iteratorResizeCallback", "typedRABCallback",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Carry iterator termination, string access and typed callbacks through the source judgments", () => {
  const profiles = [
    "forOfAbrupt", "forOfClose", "forOfSuspend", "forOfTyped", "forOfResult", "stringHook",
    "stringMutation", "stringSurface", "stringSurfaceHelper", "stringExotic",
    "stringExoticPower", "stringExoticProperties", "stringAnnexSubstr", "iteratorAttempt",
    "typedAttempt", "typedAnswer", "typedAnswerAny", "typedAnswerBool",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Retain iterator producers and final done observations", () => {
  const profiles = [
    "forOfValues",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("iteration targets, RegExp construction, typed filters and replacements share Flow semantics", () => {
  const profiles = [
    "forOfLive", "forOfArguments", "forOfArray", "forOfAssign", "forOfResize",
    "stringSplitProbe", "regExpKind", "regExpBirth", "regExpHierarchy", "typedTransform",
    "typedFilterOrder", "typedTransformCompare", "typedFilterDetach", "typedFilterDraftDetach",
    "typedFilterDraftShrink", "typedWithValues", "typedWithCalls", "typedWithEdit",
    "typedWithResize", "typedWithExtend", "typedWithShrink", "typedWithDraftShrink",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("using loops, nested exits, regexp escapes and typed copies retain their source profiles", () => {
  const profiles = [
    "forOfUsingDraft", "asyncForOfUsingDraft", "moduleAsyncForOfUsingDraft", "ifChoice",
    "ifChoiceEval", "tryLoop", "tryFinally", "tryFunction", "tryForIn", "tryCatch",
    "tryReceiver", "regExpEscape", "regExpEscapeParts", "regExpEscapeType", "regExpEscapeLoop",
    "regExpUnicodeError", "stringPair", "typedRelative", "typedChange", "typedChangePreserves",
    "typedChangeKind", "typedChangeLength", "typedChangeInvalid", "typedChangeBorrow",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("composed catch and switch bindings, regular expressions and in-place typed arrays", () => {
  const profiles = [
    "tryBindings", "tryScope", "tryScopeEval", "parameterScope", "regExpStatement",
    "regExpTemplate", "trySwitch", "switchMatch", "switchScope", "switchScopeEval", "typedSort",
    "typedSortExplicit", "typedSortValues", "typedReverse", "typedReverseViews",
    "typedReverseLength", "typedSortLength", "typedReverseProps", "typedSortPrimitive",
    "typedSortGate",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("assert error-family effects, Unicode methods, copying and stable sorting", () => {
  const profiles = [
    "tryDelete", "tryWith", "errorFamily", "errorFamilyProperty", "errorFamilyConstructor",
    "regExpDot", "regExpPoint", "regExpCell", "regExpCodePoint", "regExpSetAlias", "regExpLink",
    "iteratorCopy", "typedSortStable", "iteratorMap", "iteratorMapStrict", "iteratorMapSloppy",
    "iteratorBuild", "iteratorBuildProperties",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Error observations, RegExp updates and array construction preserve each outcome", () => {
  const profiles = [
    "tryErrors", "errorRender", "errorAbrupt", "errorIntegrity", "errorIdentity",
    "errorIdentityConstructor", "errorIdentityCross", "errorIdentityDynamic", "errorPrototype",
    "errorPrototypeProperty", "regExpRecompile", "regExpCompileAlias", "regExpCompileGuard",
    "regExpCompileCoercion", "iteratorCells", "iteratorCellsArray", "iteratorMutate",
    "htmlDDAFrom", "htmlDDATypedFrom",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Error construction, string callbacks and abrupt loop clauses preserve observable order", () => {
  const profiles = [
    "errorCause", "errorCauseNative", "errorSequence", "errorSequenceArray", "errorReceiverBag",
    "errorCreateCopy", "aggregateFields", "aggregateFieldsProperty", "aggregateTarget",
    "aggregateTargetEval", "aggregateIter", "aggregateIterArray", "aggregateIterOrder",
    "stringRawTag", "stringCast", "stringCallback", "stringLocaleUnicode", "stringCaseChecks",
    "stringLocaleFields", "stringCaseProjection", "stringCaseFallback", "stringLocaleFallback",
    "tryCompletion", "tryInteger", "jumpCatch", "jumpLine",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Resizable array observations retain the source commands, callback order and typed storage", () => {
  const profiles = [
    "typedSortResize", "typedRABViews", "iteratorStable", "iteratorStableArray",
    "typedRABStable", "typedRABStableArray", "typedRABResult", "iteratorAt", "typedRABAt",
    "iteratorLocate", "typedRABLocate", "regExpUnicodeMatch", "stringIndexLoop",
    "stringCharLoop", "regExpUnicodeExec", "regExpUnicodeRows", "jumpSum", "jumpEval", "jumpLet",
    "jumpBlock",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Check scope exits, regular expression guards and resizable view histories", () => {
  const profiles = [
    "jumpGroup", "blockBindings", "blockLeave", "blockMissing", "blockRedeclare",
    "regExpUnicodeLoop", "regExpLegacyMatch", "regExpLegacyParts", "regExpThrow",
    "regExpMatchReject", "iteratorSearch", "typedRABWindow", "typedRABLength",
    "typedRABTracking", "typedRABProbe", "typedRABProbeDirect", "typedRABProbeHelpers",
    "iteratorFloat", "typedRABFloat",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Compose direct and indirect eval, regular expression callbacks and resizable views", () => {
  const profiles = [
    "blockAbrupt", "blockKeys", "evalSpread", "evalArguments", "evalOtherRealm", "evalSpacing",
    "evalBuiltin", "evalBuiltinPrivate", "evalBuiltinProperty", "evalForeignSloppy",
    "evalInheritedSloppy", "evalInheritedStrict", "regExpMatchIterator", "regExpExecError",
    "regExpExecArguments", "regExpExecReuse", "typedRABBackward", "typedRABRestored",
    "typedRABPrototype", "typedRABExhausted", "typedRABSpan", "typedRABOffset",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Compose fresh function calls, aliasing, match identity and resizing in species and overlapping array operations", () => {
  const profiles = [
    "ordinaryNew", "ordinaryNewProperty", "ordinaryReturn", "ordinaryReturnSloppy",
    "ordinaryAlias", "ordinaryAliasSloppy", "regExpWordIterator", "regExpWordFallback",
    "regExpMatchPoison", "regExpMatchSnapshot", "typedRABSlice", "typedRABSpecies",
    "typedRABMapSpecies", "typedRABCopy", "typedRABFill", "typedRABFillOne",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Compose identifier resolution, arguments, regular expression execution and resized iterator effects", () => {
  const profiles = [
    "ordinaryResolution", "ordinaryResolutionSloppy", "ordinaryCompute", "ordinaryArguments",
    "ordinaryArgumentsSloppy", "regExpMatchOrder", "regExpZero", "regExpCount", "regExpSeries",
    "typedRABBound", "typedRABZero", "typedCopyOffset", "iteratorResizeEdit",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Compare scoped calls, collected matches, string methods and typed array edit order", () => {
  const profiles = [
    "withEval", "withCapture", "withCaptureEval", "ordinaryWithSloppy", "regExpCollect",
    "stringMethod", "stringMethodRealm", "typedRABBatch", "typedRABOrigin",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Compose dynamic functions, iterator arguments, primitive conversion and typed array source collection", () => {
  const profiles = [
    "ordinaryDynamic", "ordinaryDynamicSloppy", "ordinaryDynamicStrict",
    "ordinaryParameterSloppy", "ordinaryComparator", "stringFactory", "stringGate", "stringHint",
    "typedRABSetSource",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Add caller visibility, observable method lookup and resized slice effects.", () => {
  const profiles = [
    "ordinarySine", "functionAccess", "functionAccessStrict", "functionAccessSloppy",
    "strictCaller", "strictCallerEval", "legacyCaller", "stringOverride", "stringCustom",
    "typedRABSetTarget", "iteratorResizeSlice", "iteratorSavedSlice",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Compare standard and legacy caller observations for direct and generated calls.", () => {
  const profiles = [
    "callerPolicy", "callerPolicyDynamic", "callerPolicyStrict", "callerLegacy",
    "callerLegacyDynamic",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Run variable frames, constructor probes, receiver conversions and NaN comparisons.", () => {
  const profiles = [
    "variableHoist", "variableHoistEval", "variableGlobal", "variableGlobalSloppy",
    "variableFrame", "globalConstructor", "globalDynamicConstructor", "stringGlobal",
    "stringTrimTypes", "stringTrimBox", "stringTrimJoin", "stringTrimCallable",
    "stringAtPrimitive", "typedNaNCopy", "typedNaNOrigin", "typedNaNCompare",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("Global bindings, replacement slots and immutable array views", () => {
  const profiles = [
    "globalVisibility", "globalVisibilityEval", "globalPrimitive", "globalPrimitiveSloppy",
    "globalPrimitiveStrict", "globalPrimitiveEval", "globalIdentity", "globalIdentityStrict",
    "globalTop", "globalTopSloppy", "globalTopStrict", "globalLayer", "globalLayerSloppy",
    "stringVisit", "regExpCaptureReset", "stringMatcher", "stringReplacePlain",
    "typedImmutableGate", "typedImmutableDescriptor", "typedImmutableDefine",
    "typedImmutableCreate", "typedImmutableSpecies",
  ];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows) {
    for (const lane of ["proofs", "differences"])
      assert.deepEqual(theoremNames(row, 31, lane, row.profile), Object.keys(row.audit));
    assert.throws(() => extraTheorems(row.profile, true));
  }
  const totals = compositionCoverage(rows, []);
  assert.equal(totals.files, profiles.length);
  assert.equal(totals.variants, 2 * profiles.length);
});

test("all destructuring helpers require the additional machine proof", () => {
  const profiles = ["binding", "bindingCompare", "bindingProperties",
    "write", "writeCompare", "writeProperties", "writeCompareProperties",
    "asyncBinding", "asyncBindingCompare", "asyncBindingProperties",
    "asyncForBinding", "asyncForBindingProperties"];
  const rows = profiles.map(profile => ({ ...source, profile, path: profile + ".js" }));
  for (const row of rows)
    assert.deepEqual(theoremNames(row, 31, "proofs", row.profile), Object.keys(row.audit));
  const result = compositionCoverage(rows, []);
  assert.equal(result.files, profiles.length);
  assert.equal(result.variants, 2 * profiles.length);
});

test("a verdict alone, a different case, and an unapproved axiom are insufficient", () => {
  for (const audit of [
    { "Case31.proved": [] },
    { "Case31.composed": [] },
    { "Case31.proved": [], "Case42.composed": [] },
    { "Case31.proved": [], "Case31.composed": ["Quot.sound"] },
    { "Case31.proved": ["Classical.choice"], "Case31.composed": [] },
  ]) assert.throws(() => compositionCoverage([{ ...source, audit }], []));
  assert.throws(() => compositionCoverage([source, source], []));
  assert.throws(() => compositionCoverage([], [source]));
});
