// Secondary theorems use the same CaseN and the same source echo as
// the existing Test262 verdict. Keep queue and Flow counts independent.
import assert from "node:assert/strict";
import { queueTheorems } from "./queue-proofs.mjs";

const composed = new Set([
  "temporalInfinity",
  "classPrivateOrder", "computedOrder", "computedReserved", "computedPower", "computedAccess",
  "asyncDynamic", "asyncMissing", "moduleAsyncDynamic", "asyncSourceReject", "asyncThen",
  "asyncThenGlobal", "moduleAsyncThen", "dynamicDormant", "dynamicClosure",
  "dynamicSourceDormant", "dynamicSourceClosure", "dynamicDeferredDormant",
  "dynamicDeferredClosure", "asyncSourceText", "asyncSourceDynamic", "temporalText",
  "temporalTextHelper", "temporalOptions", "temporalCalendar",
  "classPrivateMembers", "classPrivateShared", "classPrivateFields", "classPrivateBase",
  "asyncForbidden", "functionForbidden", "generatorMetaProperty", "generatorMetaConstructor",
  "generatorMeta", "generatorAsyncMeta", "generatorAsyncMetaDynamic",
  "generatorAsyncMetaProperty", "generatorAsyncMetaDynamicProperty", "temporalAccessor",
  "temporalDelta", "temporalPrecision", "temporalPrecisionCompare", "temporalPrecisionHelper",
  "classReturn", "classBindings", "classPrivateEval", "argumentCalls", "asyncArgumentCalls",
  "asyncReturned", "asyncYieldStar", "generatorMethod", "intrinsicVerify", "intrinsicIntegrity",
  "intrinsicPresence", "ownCheck", "temporalTypes",
  "classFresh", "classFactory", "classFactoryRealm", "classStampLog", "classStamp",
  "computedAbrupt", "computedYield", "temporalFrom", "temporalMoveISO", "temporalMoveDate", "temporalMoveTime",
  "temporalMoveZoned", "temporalMoveMonth", "temporalCycle", "temporalYear", "asyncClassAll",
  "asyncPromiseIter", "asyncReject", "asyncPromiseMethod", "asyncPromiseSequence",
  "intrinsicOwn", "temporalGetter", "intrinsicType",
  "classElements", "classForbidden", "classGrammar", "classGrammarProperties", "temporalInvalid",
  "temporalBuiltin", "constructors", "annexConstructors", "methodConstructors",
  "directConstructors", "temporalConstructor", "asyncElements", "asyncForWrite",
  "asyncForWriteProperties", "asyncParams", "generatorParamThrow",
  "privateScope",
  "privateGenerator", "privateGeneratorProperties",
  "classes", "computedDecimal", "classEval", "temporalProperty", "resourceMetadata",
  "editionMetadata", "atomicsMetadata", "intlProperty", "fieldProperties", "temporalBrand",
  "classComputed",
  "compoundMissing", "compoundMissingStrict",
  "classProperties", "generatorPatternThrow", "asyncGen", "compound", "compoundPrivate",
  "compoundWrite", "compoundAccess",
  "binary", "binarySloppy", "valueScripts", "binaryEffects", "longLiteral", "operatorSequence",
  "operatorGroups", "asyncDelegate",
  "annexMethods", "regExpCompileTraits",
  "boundInvocation", "boundMetadata", "boundMetadataHelper", "boundSurface", "boundDispatch",
  "boundIntrinsic", "boundNewTarget", "properties", "descriptor", "descriptorProperties",
  "functionCallVectors", "functionApplyVectors",
  "functionMetadata", "applyEffects", "applyEffectsRest",
  "deleteReference", "deleteOrdinary", "deleteOrdinarySloppy", "deleteOrdinaryStrict",
  "deleteArgs", "deleteArgsSloppy", "deleteScript", "deleteScriptSloppy",
  "deleteFinal", "deleteFinalStrict", "assignmentVariable",
  "binding", "bindingCompare", "bindingProperties",
  "write", "writeCompare", "writeProperties", "writeCompareProperties",
  "asyncBinding", "asyncBindingCompare", "asyncBindingProperties",
  "asyncForBinding", "asyncForBindingProperties",
  "arrayCallback", "callbackBranch", "arrayAccessor",
  "completionDeclarations", "completionUsingDraft", "completionFlow", "completionFlowSloppy",
]);

export function extraTheorems(profile, diagnostic) {
  if (!composed.has(profile)) return queueTheorems(profile, diagnostic);
  assert.equal(diagnostic, false, profile);
  return ["composed"];
}

export function compositionCoverage(proofs, diagnostics) {
  const count = () => ({ files: 0, variants: 0 });
  const profiles = Object.fromEntries([...composed].map(name => [name, count()]));
  const result = { ...count(), profiles };
  const paths = new Set();
  for (const row of diagnostics) assert.ok(!composed.has(row.profile), row.path);
  for (const { path, modes, profile, audit } of proofs) {
    if (!composed.has(profile)) continue;
    assert(!paths.has(path), "duplicate composed source " + path);
    paths.add(path);
    const keys = Object.keys(audit);
    const id = keys[0]?.split(".")[0];
    assert.match(id, /^Case[0-9]+$/, path);
    assert.deepEqual(keys, [id + ".proved", id + ".composed"], path);
    for (const key of keys)
      assert.deepEqual(audit[key], audit[key].length ? ["propext"] : [], key);
    for (const total of [result, profiles[profile]]) {
      ++total.files;
      total.variants += modes.length;
    }
  }
  return result;
}
