import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import { join } from "node:path";

// The mapping contains only checked-in template names. No path, module
// name or source text from the corpus is used to construct an import.
const groups = {
  ReplayClassSets: ["ClassSets"],
  ReplayEscapes: ["PropertyEscapes"],
  ReplayIdentifiers: ["UnicodeDeclarations", "UnicodeBindings"],
  ReplayDynamic: [
    "AsyncDynamicClock",
    "DynamicCoveredRejected",
    "DynamicUnaryRejected",
    "ModuleAsyncDynamicMeta",
    "AsyncDynamicThis",
    "DynamicYieldStar",
    "AsyncDynamicCycle",
    "AsyncDynamicUpdate",
    "AsyncDynamicEval",
    "AsyncDynamicIndirect",
    "AsyncDynamicCoerce",
    "AsyncDynamicErrored",
    "AsyncDynamicYieldPair",
    "AsyncDynamicForAwaitGenerator",
    "AsyncDynamicForAwait",
    "AsyncDynamicOnceScript",
    "ModuleAsyncDynamicOnce",
    "AsyncDynamicOnce",
    "DynamicIntrinsic",
    "DynamicArgumentAbrupt",
    "ModuleDynamicReuse",
    "AsyncDynamicReuse",
    "DynamicFresh",
    "DynamicInvoke",
    "DynamicOptionOrder",
    "AsyncDynamicOptionLoadSloppy",
    "AsyncDynamicOptionLoad",
    "AsyncDynamicOptionFault",
    "DynamicOptionAbrupt",
    "AsyncDynamicArgumentSloppy",
    "AsyncDynamicArgument",
    "DynamicDormant", "DynamicLeaf", "DynamicLeafSloppy", "DynamicDiagnostic", "DynamicDiagnosticSloppy",
  ],
  ReplayInvocation: [
    "WithMaskSloppy", "AsyncWithMaskSloppy",
    "AsyncNamedScopeSloppy", "AsyncNamedScopeStrict", "NamedScopeSloppy", "NamedScopeStrict",
    "AsyncGeneratorBrand",
    "AsyncGeneratorGetter",
    "AsyncGeneratorAwaitRequests",
    "AsyncGeneratorRequests",
    "AsyncGeneratorQueue",
    "SyncEvalParams",
    "AsyncEvalParams",
    "GeneratorEvalParams",
    "AsyncReturned",
  ],
  ReplayOperators: [
    "OperatorTables",
    "Binary", "BinarySloppy", "OperatorGroups", "OperatorSequence",
  ],
  ReplayBox: [
    "ObjectBox",
  ],
  ReplayPatterns: [
    "StringEntrance",
    "StringCallable",
    "StringNullMatch",
    "StringNullSplit",
    "StringNullReplace",
    "StringCast",
    "StringCallbackLog",
    "StringCallback",
    "StringReplacer",
    "StringMatchIterator",
    "StringMatchCreation",
    "StringNonCallable",
    "StringMatcher",
    "RegexpFlagWrite",
    "RegexpFlagRealm",
    "RegexpFlagAccess",
    "RegexpFlagDescriptor",
    "RegexpFlagProperty",
    "RegexpFlags",
    "StringPoison",
    "StringFlags",
    "StringSplitProbe",
    "StringSplitOrder",
    "StringHook",
    "StringGuard",
    "StringProtocolUnrelated",
    "StringSplit",
    "StringEdition",
    "StringReplace",
  ],
  ReplayStrings: [
    "StringConcat",
    "StringAbrupt",
    "StringCaseProjection",
    "StringCaseFallback",
    "StringCaseEval",
    "StringCaseChecks",
    "StringNormalize",
    "StringCaseLegacy",
    "StringCase",
    "StringObserver",
    "StringBuild",
    "StringExpression",
    "StringGetter",
    "StringForm",
    "MethodReadonly",
    "MethodTraits",
    "StringCalls",
    "StringRegExp",
    "StringSearch",
    "StringPosition",
    "ObjectLocale", "ObjectLocaleStrict",
    "StringMethodRealm",
    "StringMethod",
  ],
  ReplayOrdinary: [
    "ObjectTag",
    "BoxedMethod",
    "LegacyAccessors",
    "ObjectCreateTail",
    "ObjectCreate",
    "ObjectLineage",
    "PrimitiveDescriptor",
    "PrimitiveProto",
    "PrimitiveConstructor",
    "PrimitiveNew",
    "BigIntMethod",
    "BigIntMethodRealm",
    "BigIntConversion",
    "BigIntWidth",
  ],
  ReplaySymbols: [
    "SymbolConversion",
    "SymbolInstance",
    "SymbolAutoBoxSloppy", "SymbolAutoBoxStrict",
    "WrapperConversion",
    "SymbolWriteSloppy", "SymbolWriteStrict",
    "SymbolDescriptor",
    "SymbolRealm",
    "SymbolRegistry",
    "SymbolRegistryRealm",
    "SymbolMethod",
  ],
  ReplayBasic: [
    "Numeral", "NumeralSloppy", "NumeralEval",
    "Class", "ClassProperty", "Constants", "Constructors", "DirectConstructors", "Positive",
    "Properties", "Runtime",
  ],
  ReplayNegative: [
    "ModuleErrors", "Negative", "RawErrors",
  ],
  ReplayLive: ["ModuleLive"],
  ReplayModuleKeys: ["ModuleAsyncKeys"],
  ReplayImportSpace: ["ModuleSpace", "AsyncSpace", "AsyncSpaceStrict", "AsyncSpaceSloppy"],
  ReplayModules: [
    "ModuleOrder", "ModuleOrderEdition",
    "ModuleJSON", "ModuleJSONProperty", "ModuleAsyncJSON",
    "ModuleBindings", "ModuleHashbang",
    "Module", "ModuleAwait", "ModuleAsync", "ModuleJobs", "ModuleTree",
    "ModuleDynamic", "AsyncDynamic", "AsyncMissing", "ModuleThen", "AsyncThen", "AsyncThenGlobal",
    "ModuleGlobal", "ModuleLocal",
  ],
  ReplayParents: [
    "ClassSpecialProperties",
    "ClassSpecial",
    "ClassFieldValue",
    "ClassPrivateShared",
    "ClassPrivateFields",
    "ClassPrivateMembers",
    "ClassPrivateBase",
    "ClassPrivateOrder",
    "ClassAsi",
    "ClassShape",
    "ClassScheduleProperties",
    "ClassSchedule",
    "ClassStaticOrder",
    "ClassStatic",
    "ClassExtends",
    "ClassOverride",
    "ClassSuper",
    "ClassDefault",
    "SuperPoison",
    "SuperKey",
    "SuperCalls",
    "SuperErrorsStrict",
    "SuperErrorsSloppy",
    "SuperErrors",
    "SuperMethod",
    "SuperUnbound",
    "DeleteFinalStrict",
    "DeleteFinal",
    "DeleteScriptSloppy",
    "DeleteScript",
    "DeleteArgsSloppy",
    "DeleteArgs",
    "DeleteOrdinaryStrict",
    "DeleteOrdinarySloppy",
    "DeleteOrdinary",
    "Delete",
  ],
  ReplayAssign: [
    "AssignmentPattern",
    "AssignmentOrderWith",
    "AssignmentOrder",
    "AssignmentClose",
    "AssignmentDescriptor",
    "AssignmentDeleted",
    "AssignmentSilent",
    "AssignmentReadonly",
    "AssignmentGlobal",
    "AssignmentVariable",
    "AssignmentEnv",
    "AssignmentProperty",
    "MemberIdentifier",
    "UpdateCoerce",
    "UpdateAccess",
    "UpdateEnv",
    "Update",
    "CompoundName",
    "CompoundPrivate",
    "CompoundWrite",
    "CompoundMissing", "CompoundMissingStrict",
    "CompoundEnv",
    "CompoundAccess",
    "Compound",
    "Assign", "AssignArray", "AssignCompare", "AssignProxy", "AssignProxyCompare",
  ],
  ReplaySpread: [
    "ClassComputed", "ClassElements", "ComputedDecimal", "ComputedYield", "Copy", "CopyCompare",
    "CopyProperty", "Spread", "SuperCompare", "SuperCopy", "SuperItems", "SuperProperty",
  ],
  ReplayArrays: [
    "ArrayScript", "IsArrayScript", "Literal",
  ],
  ReplayMutate: [
    "Concat", "ConcatCompare", "Edit", "Join", "Range", "RangeCompare",
  ],
  ReplayCallback: [
    "Callback", "CallbackBranch", "Frame",
  ],
  ReplayBinding: [
    "Binding", "LoopExit", "Write", "Yield",
  ],
  ReplayClass: [
    "FunctionOrigin",
    "ProtoRealm",
    "ClassEval", "ClassFactory", "ClassFactoryRealm", "ClassFresh", "ClassPrivateEval",
    "ClassStamp", "Defaults", "FieldProperties", "Heritage", "Inherited", "PrivateGenerator",
    "PrivateScope",
  ],
  ReplayAsync: [
    "AsyncGeneratorConstruct", "GeneratorConstructRealm", "GeneratorConstructRealms",
    "AsyncGeneratorReentry", "GeneratorSyncPromise",
    "AsyncFromHelpers",
    "AsyncFromSync", "SyncAdapterPromise",
    "AsyncForbidden",
    "AsyncYieldStar",
    "AsyncSpread", "AsyncSpreadCompare",
    "Async", "AsyncClose", "AsyncForYield", "AsyncGen", "AsyncHead", "AsyncLet", "AsyncNull",
    "AsyncTicks", "PromiseMethod",
  ],
  ReplayRequests: [
    "AsyncDelegate", "AsyncParamThrow", "AsyncParams", "AsyncReject",
  ],
  ReplayIteration: [
    "AsyncBinding", "AsyncForBinding", "AsyncForWrite",
  ],
  ReplayDescriptor: [
    "Descriptor",
  ],
  ReplaySearch: [
    "ThrowType",
    "ArgumentContext", "ArgumentEscape", "ArgumentProbe", "Arguments", "EvalErrors",
    "LegacyCaller", "Unmapped",
    "ArraySearch", "SearchEffects", "Sort", "SortCompare",
  ],
  ReplayGenerators: [
    "GeneratorAsyncFactoryStar",
    "GeneratorAsyncFactoryDynamic", "GeneratorAsyncFactory", "GeneratorAsyncFactoryProperty", "GeneratorAsyncFactoryIntrinsic", "GeneratorAsyncFactoryRealm",
    "GeneratorAsyncMeta", "GeneratorAsyncMetaProperty", "GeneratorAsyncMetaDynamic",
    "GeneratorAsyncMetaDynamicProperty",
    "ErrorFamily",
    "GeneratorControl", "GeneratorMeta", "GeneratorMethod", "YieldDelegate", "YieldSpread",
  ],
  ReplayConversions: [
    "TypedArrayConversion",
    "DataViewConversion",
  ],
  ReplayViews: [
    "DataViewPrimitive",
    "DataViewShared",
    "DataViewAccess",
    "DataViewDetachEdition",
    "DataViewHelpers",
    "DataViewEdition",
    "DataViewDirect",
    "DataViewConstruct",
    "DataViewResize",
    "DataViewBytes",
    "DataViewBrand", "DataViewDetach", "DataViewRange",
  ],
  ReplayTyped: [
    "TypedArrayBigConversion",
    "TypedArrayUpdateDetach",
    "TypedArrayUpdate",
    "TypedArrayDirectWrite",
    "TypedArrayIndexRealm",
    "TypedArrayDelete", "TypedArrayDeleteDetach", "TypedArrayDeleteStrict", "TypedArrayDeleteSloppy",
    "TypedArrayOrdinary", "TypedArrayOrdinaryDetach",
    "TypedArrayIndex", "TypedArrayIndexDetach",
    "TypedArrayResize",
    "TypedArrayDetach",
    "TypedArrayBrand", "TypedArrayConcrete", "TypedArrayConstructor", "TypedArrayInheritance",
    "TypedArrayProperty",
  ],
  ReplaySpecies: [
    "Species", "SpeciesCapture", "SpeciesEdit", "SpeciesEditProperty", "SpeciesEditRealm",
    "SpeciesProbe", "SpeciesProperty", "SpeciesRealm",
  ],
  ReplayExpressions: [
    "Accessor", "Forward", "ObjectDefaults", "ObjectLiteral", "Setter",
  ],
  ReplayFunctions: [
    "AsyncRendering",
    "AsyncNativeError",
    "AsyncSourceText", "AsyncSourceDynamic",
    "ArgumentCalls", "ArgumentDefaults", "AsyncArgumentCalls", "FunctionForbidden",
    "FunctionMetadata", "ParameterScope", "ScopeEval",
  ],
  ReplayFields: [
    "ClassBindings", "ClassForbidden", "ClassGrammar", "ClassGrammarProperties", "ClassReturn",
    "ComputedAbrupt",
  ],
  ReplayAsyncFields: [
    "AsyncClassAll", "AsyncClassBare", "AsyncElements", "AsyncPatternThrow",
  ],
  ReplayThenables: [
    "AsyncPromiseOrder", "AsyncPromiseOrderCompare", "AsyncPromiseResolve",
    "AsyncPromiseResolveHelper", "AsyncThenable", "AsyncThenableHelper",
  ],
  ReplayCombinators: [
    "AsyncPromiseDispatch", "AsyncPromiseInvoke", "AsyncPromiseIter",
  ],
  ReplayMixed: [
    "PromiseFlow", "PromiseFlowRejected",
    "PromiseBarrier",
    "PromiseCallable",
    "PromiseExecutor",
    "PromiseStaticRejected", "PromiseTryEdition",
    "PromiseStatic",
    "PromiseTry",
    "AsyncPromiseTryArgs",
    "AsyncPromiseTry",
    "AsyncPromiseMixedHelper",
    "AsyncPromiseMixed",
  ],
  ReplayNamespace: ["ModuleNames", "ModuleNamespace", "ModuleMeta"],
  ReplayProxyOrigin: [
    "EnumerateTraps",
    "EnumerateProxy",
    "Enumerate",
    "IntrinsicVerify",
    "IntrinsicType",
    "IntrinsicIntegrity",
    "IntrinsicOwn",
    "OwnCheck",
    "WithScopeTail",
    "WithScope",
    "ProxyWith",
    "ProxyPrototype",
    "ProxyCall",
    "ProxyCreate",
    "ProxyEffects",
    "ProxyOrigin",
  ],
  ReplayPromises: [
    "PromiseTail", "PromiseTailRejected", "PromiseTailAsyncRejected",
    "PromiseIdentity", "PromiseIdentityRejected",
    "PromiseFollow",
    "PromiseBirth",
    "PromiseSurface", "PromiseSurfaceHelper", "PromiseSurfaceConstructor",
    "PromiseLift", "PromiseLiftConstructor",
    "AsyncPromiseCapability",
    "AsyncPromiseFinallyConstructor",
    "AsyncPromiseFinally",
    "AsyncPromiseInputs", "AsyncPromiseInputsHelper", "AsyncPromisePrototype",
    "AsyncPromiseReaction", "AsyncPromiseReactionHelper",
  ],
};

const units = new Map();
for (const [name, templates] of Object.entries(groups)) {
  for (const template of templates) {
    assert.ok(!units.has(template), "duplicate proof template " + template);
    units.set(template, name);
  }
}

export function proofTemplates() {
  return [...units.keys()];
}

export function basisFor(template) {
  assert.ok(units.has(template), "missing proof prelude for " + template);
  return units.get(template);
}

// Compile each group once in the worker's private directory, on first use.
// The .oleans contain only the fixed term elaborators and model imports.
// All per-source equalities and theorem audits stay in the replay process.
export function prepareBases({ dir, lean, src }) {
  const prepared = new Map();
  const settings = src("test262/Replay.lean");
  function compile(unit, file) {
    const name = unit + ".lean";
    writeFileSync(join(dir, name), src("test262/" + file));
    const output = lean(unit, ["-o", unit + ".olean", name], "", dir);
    assert.equal(output, "", "unexpected output when preparing " + unit);
  }
  compile("ReplayBasis", "Prelude.lean");
  return template => {
    const unit = basisFor(template);
    if (!prepared.has(unit)) {
      compile(unit, unit + ".lean");
      prepared.set(unit, "import " + unit + "\n\n" + settings);
    }
    return prepared.get(unit);
  };
}
