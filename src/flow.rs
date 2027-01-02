//! UserProof is trusted Lean source and can execute arbitrary code as the user.
//! No bundle, source text or generated file selects a proof to execute.
use crate::{
    Error, HELP, Report, Result, Snapshot, argument, inputs,
    lean::{self, Audit, Build},
    number, sha256, single_path,
    whole_file::{Module, embedded},
};
use serde_json::json;
use std::{
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

#[cfg(test)]
#[path = "flow_tests.rs"]
mod tests;

pub const PROFILE: &str = "flow-v1";
const SCHEMA: &str = "js-lean.flow-report/1";
const TRUST: &str = "Flow check executes trusted Lean source with your permissions, without a sandbox. Never supply untrusted code or proof bundles.";

// Only the fixed model is present on the import path during the model audit.
// FlowInput and UserProof are per-job modules in a fresh directory.
const MODEL: &[Module] = embedded!(
    FlowPlan,
    FlowRun,
    NumberValue,
    Syntax,
    TextValue,
    ValueLogic,
    ValueInput,
    ValueDomain,
    ObjectModel,
    NumberPrecision,
    NumberOrder,
    Test262DecimalGrid,
    Test262DecimalRound,
    Test262Decimal,
    Test262Number,
    Test262ConstantNumbers,
    ValueSource,
    Test262Source,
    Test262PropertySyntax,
    ObjectAccess,
    ObjectRules,
    Test262Assert,
    Test262PropertyHelper,
    Test262PropertySites,
    Test262Properties,
    Test262Methods,
    Test262Globals,
    Test262ConstantSyntax,
    Test262ConstantSites,
    Test262ConstantProbe,
    Test262NumberSurfaceConstants,
    FlowSyntax,
    ObjectDescriptor,
    ObjectToDescriptor,
    ObjectCompound,
    ObjectCompoundOrder,
    ObjectAssignPlan,
    ObjectToPrimitive,
    ObjectToPrimitiveLaws,
    ObjectExoticPrimitive,
    ObjectCompoundBinary,
    Test262ObjectBoxNumbers,
    Test262NumberExponent,
    Test262NumericText,
    NumberArithmetic,
    FlowNumber,
    Test262BinaryBits,
    Machine,
    Correspondence,
    FlowPrimitive,
    ObjectAssignTrace,
    ObjectAssign,
    ObjectAssignOrder,
    ObjectKeys,
    ObjectEffects,
    ObjectAssignOrdinary,
    ObjectAssignFrame,
    ObjectAssignBox,
    ObjectArrayLength,
    ObjectArrayTrim,
    ObjectArrayBlock,
    ObjectArrayWrite,
    ObjectArrayAssign,
    ObjectArrayIndex,
    ObjectArrayCreate,
    ObjectArraySearchWindow,
    ObjectArraySearchProbe,
    ObjectArraySearchScan,
    ObjectArraySearchMatch,
    ObjectArraySearch,
    ObjectArrayCallbackPlan,
    FlowRealm,
    FlowWorld,
    Test262DecimalEquiv,
    Test262NumberTextGrid,
    Test262NumberText,
    Test262StringInteger,
    FlowLooseEquality,
    FlowConversions,
    ObjectProxyChecks,
    ObjectDefineOwn,
    ObjectArrayDefine,
    ObjectArrayDescriptor,
    ObjectDefineProperty,
    ObjectCollectDescriptors,
    ObjectDefineProperties,
    FlowArrayStore,
    FlowPrivate,
    FlowProxyPath,
    ObjectProxyDispatch,
    ObjectProxySet,
    ObjectProxyAssign,
    ObjectBounds,
    ObjectPrototypeWalk,
    ObjectPrototype,
    ObjectPrototypeAPI,
    ObjectPrototypeChange,
    ObjectStringExotic,
    FlowLookup,
    FlowCoercion,
    FlowProperty,
    ObjectProxyForward,
    FlowProxyTrap,
    FlowProxyMeta,
    ObjectOwnDescriptors,
    FlowDescriptorInput,
    ObjectIntegrityLevel,
    ObjectIntegrityCheck,
    ObjectIntegrityExt,
    ObjectIntegrityWalk,
    ObjectIntegrityOps,
    ObjectIntegrityTrace,
    ObjectIntegrityOrdinary,
    ObjectIntegrityProxy,
    FlowProxyOwn,
    ObjectArrayForward,
    FlowProxyDefine,
    ObjectArrayCallbackStep,
    ObjectArrayCallbackScan,
    ObjectArrayCallback,
    ObjectArrayCallbackTrace,
    ObjectCallbackFrames,
    ObjectFunctionDispatch,
    ObjectArguments,
    ObjectArgumentsList,
    ObjectFunctionArguments,
    ObjectArgumentReads,
    ObjectArgumentStop,
    ObjectArgumentList,
    ObjectProxyKeyList,
    FlowProxyKeys,
    FlowDescriptor,
    FlowObject,
    ObjectBoxing,
    ObjectBoxingLaws,
    ObjectLineage,
    ObjectLineageErrors,
    ObjectCompoundProperty,
    ObjectDelete,
    FlowDelete,
    FlowProxySet,
    FlowCompletion,
    FlowCallbackProgram,
    FlowCallback,
    ObjectBoundForward,
    ObjectClassHeritage,
    ObjectClassConstructor,
    ObjectBoundConstruct,
    ObjectBoundProperties,
    ObjectBoundLength,
    ObjectOutcomeTrace,
    ObjectBoundMetadata,
    FlowBindProgram,
    FlowBind,
    FlowInstance,
    ObjectArrayEditPlan,
    ObjectArrayEditSetup,
    ObjectArrayEditAction,
    ObjectArrayEditTrace,
    ObjectArrayEnds,
    ObjectArrayEdit,
    ObjectArrayRangePlan,
    ObjectStringIndex,
    ObjectStringSegment,
    ObjectStringConversion,
    ObjectErrorField,
    ObjectErrorText,
    ObjectProxyHas,
    Test262ErrorCauseInstall,
    FlowErrors,
    ObjectIsArray,
    ObjectTag,
    FlowObjectMethods,
    ObjectApplyArguments,
    FlowForwardProgram,
    FlowForward,
    FlowConstruct,
    FlowCapture,
    ObjectProxyForwardRun,
    ObjectProxyInvoke,
    ObjectProxyRevocation,
    FlowProxyCreate,
    FlowProxyReflect,
    FlowOrdinaryFunction,
    FlowDefineClass,
    FlowSuperCall,
    ObjectTypedArray,
    ObjectDataView,
    ObjectDataViewRules,
    ObjectDataViewIndex,
    Test262Arrow,
    Test262ConstructorSyntax,
    Test262ConstructorValues,
    Test262ConstructorCalls,
    Test262TypedArrayTable,
    Test262TypedArrayRealm,
    Test262AssignSyntax,
    Test262TypedArrayOperations,
    Test262AssignInputs,
    Test262ArraySyntax,
    Test262ArrayInputs,
    Test262ArrayRead,
    Test262ArrayRealm,
    Test262ArrayStep,
    Test262ArrayLaws,
    Test262ArrayRange,
    Test262Array,
    Test262Lex,
    Test262LexFacts,
    Test262ArraySearchSyntax,
    Test262ArraySearchTerm,
    Test262ArraySearchInputs,
    Test262ArraySearchRead,
    Test262ArraySearchRealm,
    Test262ArraySearchConversion,
    Test262ArraySearchExec,
    Test262ArraySearchLaws,
    Test262ArraySearch,
    Test262SearchEffectsSyntax,
    Test262SearchEffectsBodies,
    Test262SearchEffectsDefine,
    Test262SearchEffectsInputs,
    Test262SearchEffectsRead,
    Test262SearchEffectsRealm,
    Test262SearchEffectsHeap,
    Test262SearchEffectsActions,
    Test262SearchEffectsOps,
    Test262SearchEffectsExec,
    Test262SearchEffectsTrace,
    Test262SearchEffectsLaws,
    Test262SearchEffects,
    Test262CallbackLex,
    Test262CallbackSyntax,
    Test262CallbackFormula,
    Test262CallbackBody,
    Test262CallbackInputs,
    Test262CallbackRead,
    Test262CallbackValue,
    Test262CallbackRuntime,
    Test262CallbackExec,
    Test262CallbackRuntimeLaws,
    Test262CallbackLaws,
    Test262Callback,
    Test262CallbackBranchRead,
    Test262CallbackBranchFlow,
    Test262CallbackBranchTrace,
    Test262CallbackBranch,
    Test262RealmNames,
    Test262GlobalNames,
    Test262EditLex,
    Test262ArrayLines,
    Test262ArrayBlocks,
    Test262FrameScan,
    Test262AccessorScan,
    Test262AccessorNames,
    Test262TypedArraySyntax,
    Test262TypedArrayRead,
    Test262TypedArrayExpr,
    Test262TypedArrayRun,
    Test262TypedArrayInvocation,
    Test262TypedArrayBrand,
    Test262DataViewTable,
    Test262DataViewScan,
    Test262DataViewScope,
    Test262DataViewRangeRead,
    Test262DataViewConversions,
    Test262DataViewObserve,
    Test262DataViewExecute,
    Test262DataViewRange,
    Test262DataViewNumericScan,
    ObjectBufferBytes,
    ObjectBufferInteger,
    ObjectBufferSmallFloat,
    ObjectBufferRound,
    ObjectBufferCodec,
    Test262ByteConversionRead,
    Test262ByteConversionRules,
    Test262ByteConversionBig,
    Test262BigIntConversionCast,
    FlowConversionCall,
    FlowEvaluate,
    FlowProxyInvoke,
    Test262NumericTextRules,
    Test262NumeralSeparator,
    Test262NumeralValue,
    TestNegativeGrammar,
    TestNegativeLex,
    TestNegativeHeader,
    Test262RuntimeLex,
    Test262NumeralLex,
    Test262RoundMVWindow,
    Test262RoundMV,
    FlowNumeral,
    FlowLex,
    FlowExpr,
    FlowScope,
    FlowLexical,
    FlowSource,
    FlowExecute,
    FlowLaws,
    FlowVisit,
    FlowContract,
    FlowRegistry,
    FlowResult,
    FlowMachine,
    FlowProgress,
    FlowRules,
    FlowClosure,
    FlowSharing,
    FlowCallable,
    FlowObserve,
    FlowCallbackOps,
    FlowCallbackTick,
    FlowCallbackTrace,
    FlowReflect,
    FlowStable,
    FlowCallbackBack,
    FlowForwardOps,
    FlowForwardBack,
    FlowCompare,
    FlowForwardProfile,
    FlowForwardAgreement,
    FlowForwardExact,
    FlowForwardRules,
    FlowForwardContracts,
    FlowBindContracts,
    FlowBindStages,
    FlowConstructionPath,
    FlowConstructionEntry,
    FlowControl,
    FlowLoops,
    FlowSteps,
    FlowDynamic,
    FlowUpdates,
    FlowConstructionRun,
    FlowShortRules,
    FlowLexicalFacts,
    FlowGlobalRules,
    FlowCommaRules,
    FlowChainRules,
    Test262ObjectValues,
    Test262ValueChoiceStep,
    Test262OptionalAccess,
    Test262ChainFlowStep,
    Test262ChainFlowRun,
    FlowChainMatch,
    FlowChainLink,
    FlowChainCons,
    FlowChainWitness,
    FlowPowerValue,
    FlowEagerRules,
    FlowProxyMatch,
    FlowCoercionAttempt,
    FlowCoercionOrdinary,
    FlowCoercionMatch,
    FlowCoercionOperand,
    FlowBitValue,
    FlowCoercionPlus,
    FlowErrorCause,
    FlowErrorString,
    FlowErrorRules,
    FlowConversionBig,
    FlowConversionMatch,
    FlowConversionRules,
    FlowCoercionOrder,
    FlowLoosePlan,
    FlowLooseMatch,
    FlowNumeralRules,
    ObjectPrototypeAllocation,
    FlowHeap,
    FlowArrayValid,
    FlowEffects,
    FlowCallbackRecover,
    FlowCallbackAgreement,
    FlowCallbackEvents,
    ObjectArrayDenseForEach,
    ObjectArrayDenseTrace,
    ObjectArrayDenseMapCreate,
    FlowMapShape,
    FlowMapStep,
    FlowFrames,
    FlowRanking,
    FlowMap,
    FlowArrayBuilt,
    FlowProfile,
    FlowProfileActions,
    FlowProfileTick,
    FlowProfileScan,
    FlowProfileAgreement,
    FlowProfileCompose,
    FlowFiles,
    FlowLink,
    FlowGraph,
    FlowTransfer,
    FlowCopy,
    FlowDefineRules,
    FlowLiteral,
    FlowInstall,
    FlowFunctionData,
    FlowDeleteRules,
    FlowDeletedFunction,
    FlowOrdinaryFacts,
    FlowMethodFacts,
    FlowBindStatic,
    ObjectBoundMetadataRules,
    FlowBindProfile,
    FlowConstructionTarget,
    FlowConstructionFields,
    FlowSuperReference,
    FlowSuperAccess,
    ObjectDeleteOperator,
    ObjectAssignment,
    ObjectAssignmentProperty,
    ObjectAssignmentSuper,
    ObjectDeleteSuper,
    FlowSuperAgreement,
    FlowHeritageRules,
    SuperCall,
    FlowHeritageSampling,
    FlowHeritageStages,
    FlowHeritageAgreement,
    ObjectDefaultDerived,
    FlowHeritageDefault,
    FlowPrivateRules,
    FlowPrefix,
    FlowPrivateAccess,
    FlowPrivateFields,
    Test262ClassSyntax,
    Test262ClassPrivate,
    FlowPrivateStore,
    FlowPrivateAgreement,
    FlowPrivateCall,
    FlowProxyRoute,
    FlowProxyHandler,
    FlowProxyRevocation,
    FlowProxyTarget,
    FlowProxyKeyRules,
    FlowProxyInvariants,
    FlowProxyInvokeRules,
    FlowProxyInvokeMatch,
    FlowProxyInheritance,
    ObjectHasInstance,
    ObjectHasInstanceWalk,
    FlowInstanceWalk,
    FlowInstanceMatch,
    FlowInstanceRules,
    FlowInstanceSpin,
    FlowInstanceCycle,
    ObjectErrorRealm,
    FlowErrorIdentity,
    ObjectStringHintKey,
    FlowCoercionKey,
    FlowCoercionInvariant,
    FlowCoercionReference,
    FlowCoercionArithmetic,
    FlowArrayBrandMatch,
    FlowObjectTagMatch,
    FlowScreen,
    FlowConditions,
    FlowDepth,
    FlowAdequacy,
    FlowConditionFile,
    FlowDepthRules,
    FlowCounterexample,
    FlowVisitSequence,
    FlowInspect,
    FlowRefutation,
    FlowGate,
    FlowPolicyDecision,
    FlowRequestInvariant,
    FlowPartial,
    FlowPartialSequence,
    FlowPartialMachine,
    FlowPartialFile,
    FlowPartialCalls,
    FlowPartialRules,
    FlowPartialGraph,
    FlowSpecs,
    Test262Reflexivity,
);
const AUDIT: &str = include_str!("../lean/FlowAudit.lean");
const INPUT: &str = include_str!("../lean/FlowInput.lean");
const INIT: &str = include_str!("../lean/FlowInit.lean");
const CHECK: &str = include_str!("../lean/FlowCheck.lean");
const GOAL: &str = "CheckedFlow.module_result";
const PARTIAL_CHECK: &str = include_str!("../lean/FlowPartialCheck.lean");
const PARTIAL_GOAL: &str = "CheckedFlow.module_partial";
const GRAPH_PARTIAL_CHECK: &str = include_str!("../lean/FlowGraphPartialCheck.lean");
const GRAPH_PARTIAL_GOAL: &str = "CheckedFlow.graph_partial";
const PARTIAL_GOALS: &[&str] = &["FlowInput.binding", PARTIAL_GOAL];
const GRAPH_PARTIAL_GOALS: &[&str] = &["FlowInput.binding", GRAPH_PARTIAL_GOAL];
const ISSUE: &str = include_str!("../lean/FlowIssue.lean");
const PARSE_SITE: &str = include_str!("../lean/FlowParseSite.lean");
const ISSUE_SITE: &str = include_str!("../lean/FlowIssueSite.lean");
const REFUTE: &str = include_str!("../lean/FlowRefute.lean");
const GRAPH_REFUTE: &str = include_str!("../lean/FlowGraphRefute.lean");
const REFUTE_GOAL: &str = "CheckedFlow.module_refutation";
const GRAPH_REFUTE_GOAL: &str = "CheckedFlow.graph_refutation";
const GOALS: &[&str] = &["FlowInput.binding", GOAL];
const GRAPH_INPUT: &str = include_str!("../lean/FlowGraphInput.lean");
const GRAPH_CHECK: &str = include_str!("../lean/FlowGraphCheck.lean");
const GRAPH_GOAL: &str = "CheckedFlow.graph_result";
const GRAPH_GOALS: &[&str] = &["FlowInput.binding", GRAPH_GOAL];

// Extra modules are embedded only as immutable sources. Keep the main
// verifier's import path and startup cost unchanged unless selected.
macro_rules! inference_modules {
    (lean [$( $unit:ident, )+] jscert [$( $bridge:ident, )+]) => {
        &[
            $((stringify!($unit), include_str!(concat!("../lean/", stringify!($unit), ".lean"))),)+
            $((stringify!($bridge), include_str!(concat!("../jscert/", stringify!($bridge), ".lean"))),)+
        ]
    };
}

const INTEGER_MODEL: &[Module] = inference_modules! {
    lean [
        FlowEffect,
        FlowObjectEffect,
        Test262BinarySource,
        Test262BinaryLex,
        Test262ObjectBoxLex,
        Test262DefaultsSyntax,
        Test262GeneratorMetaSyntax,
        Test262ProtoRealmSyntax,
        Test262ProtoRealmTerms,
        Test262ProtoRealmRead,
        Test262ProxyOriginSyntax,
        Test262ProxyOriginTerms,
        Test262ProxyOriginPlan,
        Test262ProxyOriginRead,
        Test262ProxyOriginSetup,
        Test262ProxyCallSyntax,
        Test262ProxyCallTerms,
        ObjectArrayLiteral,
        Test262ObjectBoxSyntax,
        Test262ObjectBoxRealm,
        Test262CompoundNumbers,
        Test262ObjectBoxTerms,
        Test262ObjectBoxExpressions,
        Test262ObjectBoxRead,
        Test262ObjectBoxValues,
        Test262ObjectBoxRun,
        Test262ObjectBoxEval,
        Test262ObjectBoxCommands,
        Test262ObjectBox,
        Test262CompoundArithmetic,
        ObjectArraySortOrder,
        Test262BinaryOrder,
        Test262BinaryRealm,
        Test262BinaryBody,
        Test262BinaryConversion,
        Test262BinaryEquality,
        Test262BigIntRadix,
        Test262BinaryBig,
        ObjectRelational,
        Test262BinaryArithmetic,
        Test262BinarySyntax,
        Test262BinaryMethods,
        Test262BinaryOperands,
        Test262BinaryExpr,
        Test262BinaryCalls,
        Test262BinaryStore,
        Test262BinaryLiteral,
        Test262BinaryEval,
        Test262BinaryException,
        Test262BinaryStatement,
        Test262BinaryRead,
        Test262BinaryRun,
        Test262Binary,
        FlowBinaryEffect,
        FlowBinaryLiteral,
        FlowObjectAccept,
        FlowBinaryAssign,
        FlowBinaryArithmetic,
        FlowBinaryEquality,
        FlowBinaryOperator,
        FlowBinaryCalls,
        FlowBinaryExpr,
    ]
    jscert [
        JFlowComma,
        JModelNumbers,
        JFlowArithmetic,
        JFlowArithmeticTree,
        JFlowEnvironment,
        JFlowReadFormula,
        JFlowCertificate,
        JFlowIntegers,
        JFlowArguments,
        JFlowAnalyze,
        JFlowRequire,
        JFlowApplication,
        JFlowFrames,
        JFlowLocals,
        JFlowDirect,
        JFlowBindings,
        JFlowBlocks,
        JFlowCallArguments,
        JFlowCallLift,
        JFlowCondition,
        JFlowBranches,
        JFlowControl,
        JFlowJournal,
        JFlowPieces,
        JFlowLexical,
        JFlowNestedControl,
        JFlowWrites,
        JFlowModify,
        JFlowUpdates,
        JFlowLogicalWrites,
        JFlowExpressionStmt,
        JFlowReaders,
        JFlowActions,
        JFlowActionBind,
        JFlowActionValue,
        JFlowActionStore,
        JFlowActionOperators,
        JFlowActionChoice,
        JFlowActionArguments,
        JFlowActionCall,
        JFlowActionThen,
        JFlowActionFinish,
        JFlowActionBranch,
        JFlowActionDeclare,
        JFlowActionReader,
        JFlowActionScan,
        JFlowLinkCalls,
        JFlowAssembly,
        JFlowObligations,
        JFlowCallPolicy,
        JFlowChallenges,
        JFlowBigIntGate,
        JFlowDispute,
    ]
};
const INTEGER_AUDIT: &str = include_str!("../lean/FlowIntegerAudit.lean");
const INTEGER_INPUT: &str = include_str!("../lean/FlowIntegerInput.lean");
const LINKED_INPUT: &str = include_str!("../lean/FlowLinkedInput.lean");
const INFER: &str = include_str!("../lean/FlowInfer.lean");
const INTEGER_GATE: &str = "JsProof.JSCert.FlowBridge.Assembly.automatic";
const INFER_GOAL: &str = "InferredFlow.module_result";
const INFER_GOALS: &[&str] = &["FlowInput.binding", "FlowLinkedInput.supported", INFER_GOAL];

fn model_id(integers: bool) -> String {
    let mut parts = vec![PROFILE.to_owned()];
    for (name, source) in MODEL.iter().copied().chain([
        ("FlowAudit", AUDIT),
        ("FlowInput", INPUT),
        ("FlowInit", INIT),
        ("FlowCheck", CHECK),
        ("FlowPartialCheck", PARTIAL_CHECK),
        ("FlowGraphPartialCheck", GRAPH_PARTIAL_CHECK),
        ("FlowIssue", ISSUE),
        ("FlowRefute", REFUTE),
        ("FlowGraphRefute", GRAPH_REFUTE),
        ("FlowGraphInput", GRAPH_INPUT),
        ("FlowGraphCheck", GRAPH_CHECK),
        ("toolchain", lean::TOOLCHAIN),
    ]) {
        parts.push(format!("{name}={}", sha256(source)));
    }
    if integers {
        for (name, source) in INTEGER_MODEL.iter().copied().chain([
            ("FlowIntegerAudit", INTEGER_AUDIT),
            ("FlowIntegerInput", INTEGER_INPUT),
            ("FlowLinkedInput", LINKED_INPUT),
            ("FlowInfer", INFER),
        ]) {
            parts.push(format!("{name}={}", sha256(source)));
        }
    }
    sha256(&parts.join("\n"))
}

fn gates(source: &str) -> Result<Vec<&str>> {
    let mut names = Vec::new();
    for line in source.lines() {
        let Some(name) = line.trim().strip_prefix("#print axioms ") else {
            continue;
        };
        let name = name.trim();
        if !name.contains('.')
            || name.split('.').any(str::is_empty)
            || name.contains(char::is_whitespace)
            || names.contains(&name)
        {
            return Err(Error::new("audit", "invalid FlowAudit theorem inventory"));
        }
        names.push(name);
    }
    if names.is_empty() {
        return Err(Error::new("audit", "missing FlowAudit theorems"));
    }
    Ok(names)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Purpose {
    Initialize,
    Total,
    Partial,
    Refute,
}

struct Request {
    input: Snapshot,
    dependencies: Vec<Snapshot>,
    path: PathBuf,
    trusted_proof: Option<String>,
    purpose: Purpose,
    timeout: Duration,
}

fn read(path: &Path, limit: u64) -> Result<String> {
    inputs::read_limited(path, limit)
        .map_err(|e| Error::new(&e.code, format!("{}: {}", path.display(), e.message)))
}

fn request(command: &str, mut args: Vec<String>) -> Result<Request> {
    let purpose = match command {
        "init" => Purpose::Initialize,
        "check" => Purpose::Total,
        "partial" => Purpose::Partial,
        "refute" => Purpose::Refute,
        _ => return Err(Error::new("usage", HELP)),
    };
    let flag = if purpose == Purpose::Initialize {
        "--out"
    } else {
        "--trusted-proof"
    };
    let path = argument(&mut args, flag)?
        .map(PathBuf::from)
        .ok_or_else(|| Error::new("usage", format!("flow {command} requires {flag} FILE.lean")))?;
    let timeout =
        Duration::from_millis(number(&mut args, "--timeout-ms", 90000, 1, 300000)? as u64);
    if let Some(i) = args.iter().position(|s| s == "--json") {
        args.remove(i);
    }
    let mut paths = Vec::new();
    while let Some(dependency) = argument(&mut args, "--with")? {
        paths.push(PathBuf::from(dependency));
    }
    let src = single_path(&args)?;
    let module = module_name(src)?;
    if path.extension().is_none_or(|s| s != "lean") {
        return Err(Error::new(
            "unsupported-extension",
            format!("{flag} requires a .lean file"),
        ));
    }
    let input = Snapshot {
        module: module.to_owned(),
        source: read(src, inputs::MAX_INPUT)?,
        spec: String::new(),
        paths: None,
    };
    let mut dependencies = Vec::with_capacity(paths.len());
    if !paths.is_empty() {
        let parent = fs::canonicalize(src)?.parent().map(Path::to_owned);
        let mut seen = std::collections::BTreeSet::from([module.to_owned()]);
        for file in paths {
            let name = module_name(&file)?;
            if !seen.insert(name.to_owned()) {
                return Err(Error::new(
                    "flow-duplicate",
                    format!("repeated module {name}"),
                ));
            }
            if fs::canonicalize(&file)?.parent() != parent.as_deref() {
                return Err(Error::new(
                    "flow-path",
                    "--with files must be siblings of the entry module",
                ));
            }
            dependencies.push(Snapshot {
                module: name.to_owned(),
                source: read(&file, inputs::MAX_INPUT)?,
                spec: String::new(),
                paths: None,
            });
        }
    }
    let trusted_proof = if purpose != Purpose::Initialize {
        Some(read(&path, inputs::MAX_CERT)?)
    } else {
        // Fast diagnostic before building the model. create_new enforces this
        // again when writing, including a file that appeared during the build.
        if path.symlink_metadata().is_ok() {
            return Err(exists(&path));
        }
        None
    };
    Ok(Request {
        input,
        dependencies,
        path,
        trusted_proof,
        purpose,
        timeout,
    })
}

fn module_name(src: &Path) -> Result<&str> {
    src.file_name()
        .and_then(|s| s.to_str())
        .filter(|name| inputs::valid_module(name))
        .ok_or_else(|| {
            Error::new(
                "unsupported-extension",
                "expected an ASCII .js or .mjs module",
            )
        })
}

fn exists(path: &Path) -> Error {
    Error::new(
        "output-exists",
        format!("refusing to overwrite {}", path.display()),
    )
}

fn write_template(path: &Path, text: &str) -> Result<()> {
    if text.trim().is_empty() {
        return Err(Error::new("audit", "FlowInit produced an empty template"));
    }
    let mut output = File::create_new(path).map_err(|e| {
        if e.kind() == std::io::ErrorKind::AlreadyExists {
            exists(path)
        } else {
            Error::new("io-error", format!("{}: {e}", path.display()))
        }
    })?;
    output.write_all(text.as_bytes())?;
    Ok(())
}

fn compile(build: &Build, cwd: &Path, name: &str, text: &str) -> Result<()> {
    let file = format!("./{name}.lean");
    fs::write(cwd.join(&file), text)?;
    let target = format!("{name}.olean");
    let output = if name == "UserProof" {
        // Ask for positions on the original invocation. Never execute a
        // trusted script twice for the sake of a diagnostic.
        build.lean_with(cwd, name, &["--json", "-o", &target, &file], |log| {
            crate::diagnostics::proof_script(text, log)
        })?
    } else {
        build.lean(cwd, name, &["-o", &target, &file])?
    };
    if !output.is_empty() {
        return Err(Error::new(
            "audit",
            format!("unexpected output from {name}.lean"),
        ));
    }
    Ok(())
}

// On an input failure, ask the same reader for a source location. The
// embedded projection runs before any trusted proof can be imported.
// A failed or missing projection cannot change a verification outcome.
fn parse_site(build: &Build, cwd: &Path, includes: &str) -> Result<String> {
    let reader = if includes.is_empty() {
        r#"single (include_str "source.mjs")"#.to_owned()
    } else {
        format!(r#"graph [⟨include_str "module.txt", include_str "source.mjs"⟩{includes}]"#)
    };
    let driver = format!(
        "import Lean.Elab.Term\n{PARSE_SITE}\nopen JsProof.Flow.ParseSite\n#eval IO.println (render ({reader}))\n"
    );
    fs::write(cwd.join("FlowParseDiagnostic.lean"), driver)?;
    build.lean(cwd, "FlowParseDiagnostic", &["./FlowParseDiagnostic.lean"])
}

fn bind_sources(
    build: &Build,
    cwd: &Path,
    input: &Snapshot,
    dependencies: &[Snapshot],
) -> Result<()> {
    // Only indices from this loop enter the Lean template. Names and sources
    // are read from the snapshots by include_str, never interpolated as code.
    let mut includes = String::new();
    for (i, file) in dependencies.iter().enumerate() {
        fs::write(cwd.join(format!("name{i}.txt")), &file.module)?;
        fs::write(cwd.join(format!("file{i}.mjs")), &file.source)?;
        includes.push_str(&format!(
            r#",⟨include_str "name{i}.txt", include_str "file{i}.mjs"⟩"#
        ));
    }
    let graph;
    let template = if dependencies.is_empty() {
        INPUT
    } else {
        graph = GRAPH_INPUT.replace("-- DEPENDENCIES", &includes).replace(
            "flowImage% 0",
            &format!("flowImage% {}", dependencies.len()),
        );
        &graph
    };
    compile(build, cwd, "FlowInput", template).map_err(|mut e| {
        if e.code == "tool-failure"
            && let Ok(receipt) = parse_site(build, cwd, &includes)
            && let Some(mut error) = crate::diagnostics::flow_parse(input, dependencies, &receipt)
        {
            error.lean_details = Some(e.message);
            return error;
        }
        e.message = format!("{}: {}", input.module, e.message);
        e
    })
}

// Select the final theorem independently of the proof file. A partial
// certificate cannot be used to discharge a total check or a batch row.
fn check_proof(
    build: &Build,
    cwd: &Path,
    proof: &str,
    graph: bool,
    purpose: Purpose,
) -> Result<(Audit, &'static str)> {
    let (source, goals) = match (purpose, graph) {
        (Purpose::Total, false) => (CHECK, GOALS),
        (Purpose::Total, true) => (GRAPH_CHECK, GRAPH_GOALS),
        (Purpose::Partial, false) => (PARTIAL_CHECK, PARTIAL_GOALS),
        (Purpose::Partial, true) => (GRAPH_PARTIAL_CHECK, GRAPH_PARTIAL_GOALS),
        _ => return Err(Error::new("usage", HELP)),
    };
    compile(build, cwd, "UserProof", proof)?;
    Ok((final_proof(build, cwd, source, goals)?, goals[1]))
}

// Only the tag and positive one-based declaration index are staged.
// The embedded final statement checks both as literals in the kernel.
fn issue_proposal(output: &str) -> Result<(u32, &str)> {
    let invalid = || Error::new("audit", "invalid Flow refutation proposal");
    let line = output.strip_suffix('\n').unwrap_or(output);
    let (raw, reason) = line.split_once(' ').ok_or_else(invalid)?;
    let id: u32 = raw.parse().map_err(|_| invalid())?;
    if id == 0
        || raw != id.to_string()
        || !matches!(reason, "precondition" | "postcondition" | "divergence")
    {
        return Err(invalid());
    }
    Ok((id, reason))
}

fn final_proof(build: &Build, cwd: &Path, source: &str, goals: &[&str]) -> Result<Audit> {
    fs::write(cwd.join("FlowCheck.lean"), source)?;
    let output = build.lean(cwd, "FlowCheck", &["./FlowCheck.lean"])?;
    lean::audit(&output, goals)
}

fn check_refutation(
    build: &Build,
    cwd: &Path,
    proof: &str,
    graph: bool,
) -> Result<(Audit, u32, String)> {
    compile(build, cwd, "UserProof", proof)?;
    fs::write(cwd.join("FlowIssue.lean"), ISSUE)?;
    let proposed = build.lean(cwd, "FlowIssue", &["./FlowIssue.lean"])?;
    let (entry, reason) = issue_proposal(&proposed)?;
    let (template, goal) = if graph {
        (GRAPH_REFUTE, GRAPH_REFUTE_GOAL)
    } else {
        (REFUTE, REFUTE_GOAL)
    };
    let checked = template
        .replace("ENTRY_SLOT", &entry.to_string())
        .replace("ISSUE_KIND", reason);
    let audit = final_proof(build, cwd, &checked, &["FlowInput.binding", goal])?;
    Ok((audit, entry, reason.to_owned()))
}

// Only the checked entry and one of the three literal issue tags enter
// the display driver. Build from the original snapshots in another job.
// UserProof is never imported by the locator.
fn refutation_site(build: &Build, req: &Request, entry: u32, reason: &str) -> Result<String> {
    let reader = if req.dependencies.is_empty() {
        "single FlowInput.source"
    } else {
        "graph FlowInput.files"
    };
    let tag = match reason {
        "precondition" => ".precondition",
        "postcondition" => ".postcondition",
        "divergence" => ".divergence",
        _ => return Err(Error::new("audit", "unknown Flow issue")),
    };
    let job = build.job(&req.input)?;
    let cwd = job.path();
    bind_sources(build, cwd, &req.input, &req.dependencies)?;
    let driver = format!(
        "import FlowInput\n{ISSUE_SITE}\nopen JsProof.Flow.IssueSite\n#eval IO.println (render ({reader} {entry} {tag}))\n"
    );
    fs::write(cwd.join("FlowDiagnostic.lean"), driver)?;
    build.lean(cwd, "FlowDiagnostic", &["./FlowDiagnostic.lean"])
}

fn sources(req: &Request) -> Vec<serde_json::Value> {
    std::iter::once(&req.input).chain(&req.dependencies)
        .map(|file| json!({
            "module":file.module, "sourceBytes":file.source.len(), "sourceSha256":sha256(&file.source),
        })).collect()
}

fn proof_error(mut error: Error, path: &Path) -> Error {
    if let Some(mark) = &mut error.location
        && mark.origin == "proof"
    {
        // Only the caller's explicit proof path can be displayed.
        mark.file = path.display().to_string();
        mark.module = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("proof")
            .to_owned();
    } else {
        error.message = format!("{}: {}", path.display(), error.message);
    }
    error
}

fn one(build: &Build, req: &Request) -> Result<serde_json::Value> {
    let input = &req.input;
    let path = &req.path;
    let template;
    let input_start = Instant::now();
    let job = build.job(input)?;
    let cwd = job.path();
    let graph = !req.dependencies.is_empty();
    bind_sources(build, cwd, input, &req.dependencies)?;
    if build.gates.contains_key(INTEGER_GATE) {
        compile(build, cwd, "FlowLinkedInput", LINKED_INPUT)?;
        compile(build, cwd, "FlowIntegerInput", INTEGER_INPUT)?;
    }
    let input_ms = input_start.elapsed().as_millis();
    let action = Instant::now();
    let mut counterexample = None;
    let (status, proof, audit, goal) = if req.purpose == Purpose::Refute {
        let proof = req
            .trusted_proof
            .as_deref()
            .ok_or_else(|| Error::new("usage", HELP))?;
        let (audit, entry, reason) =
            check_refutation(build, cwd, proof, graph).map_err(|e| proof_error(e, path))?;
        counterexample = Some((entry, reason));
        (
            "refuted",
            proof,
            audit,
            Some(if graph {
                GRAPH_REFUTE_GOAL
            } else {
                REFUTE_GOAL
            }),
        )
    } else if let Some(proof) = &req.trusted_proof {
        let (audit, goal) =
            check_proof(build, cwd, proof, graph, req.purpose).map_err(|e| proof_error(e, path))?;
        (
            if req.purpose == Purpose::Partial {
                "partial-correctness"
            } else {
                "proved"
            },
            proof.as_str(),
            audit,
            Some(goal),
        )
    } else {
        fs::write(cwd.join("FlowInit.lean"), INIT)?;
        template = build.lean(cwd, "FlowInit", &["--run", "./FlowInit.lean"])?;
        write_template(path, &template)?;
        ("initialized", template.as_str(), Audit::new(), None)
    };
    let elapsed = action.elapsed().as_millis();
    let checked = goal.is_some();
    let mut data = json!({
        "ok":req.purpose != Purpose::Refute, "status":status, "goal":goal, "executedTrustedProof":checked,
        "sources":sources(req), "module":input.module, "sourceBytes":input.source.len(), "sourceSha256":sha256(&input.source),
        "proofFile":path, "proofBytes":proof.len(), "proofSha256":sha256(proof),
        "proofAudit":audit, "inputMs":input_ms,
        "proofMs":checked.then_some(elapsed), "initMs":(!checked).then_some(elapsed),
    });
    if matches!(req.purpose, Purpose::Total | Purpose::Partial) {
        data["terminationProved"] = json!(req.purpose == Purpose::Total);
        data["prefixSafetyProved"] = json!(true);
    }
    if let Some((entry, reason)) = counterexample {
        data["counterexample"] = json!({"entry":entry, "reason":reason});
        // Failure to recover an unambiguous source position cannot
        // invalidate a counterexample already checked by the kernel.
        let receipt = refutation_site(build, req, entry, &reason).ok();
        data["diagnostics"] = json!([crate::diagnostics::flow(
            input,
            &req.dependencies,
            entry,
            &reason,
            receipt.as_deref()
        )]);
    }
    Ok(data)
}

fn common(build: &Build, start: Instant, timeout: Duration, command: &str) -> serde_json::Value {
    json!({
        "schema":SCHEMA, "profile":PROFILE, "mode":"strict-module", "command":command,
        "trust":TRUST, "sandboxed":false,
        "modelSha256":model_id(build.gates.contains_key(INTEGER_GATE)), "modelAudit":build.gates,
        "run":{
            "threads":1, "lean":build.version, "toolchain":lean::TOOLCHAIN.trim(),
            "timeoutMs":timeout.as_millis(), "leanMemoryLimitMiB":1024,
            "coldMs":build.cold_ms, "elapsedMs":start.elapsed().as_millis(),
        },
    })
}

// Every proof is named on the command line. Do not execute a manifest,
// a file named by a JS module, or code obtained from a proof bundle.
fn batch_requests(mut args: Vec<String>) -> Result<(Duration, Vec<Request>)> {
    let timeout =
        Duration::from_millis(number(&mut args, "--timeout-ms", 90000, 1, 300000)? as u64);
    if let Some(i) = args.iter().position(|s| s == "--json") {
        args.remove(i);
    }
    if args.is_empty() {
        return Err(Error::new("usage", HELP));
    }
    // Validate every group before reading any inputs. Each --with belongs
    // to the module before the next explicit proof.
    let mut groups = Vec::new();
    let mut tail = &args[..];
    while !tail.is_empty() {
        if tail[0].starts_with("--") {
            return Err(Error::new("usage", HELP));
        }
        let mut end = 1;
        while tail.get(end).is_some_and(|arg| arg == "--with") {
            if tail.get(end + 1).is_none_or(|arg| arg.starts_with("--")) {
                return Err(Error::new("usage", HELP));
            }
            end += 2;
        }
        if tail.get(end).is_none_or(|arg| arg != "--trusted-proof")
            || tail.get(end + 1).is_none_or(|arg| arg.starts_with("--"))
        {
            return Err(Error::new("usage", HELP));
        }
        groups.push(&tail[..end + 2]);
        tail = &tail[end + 2..];
    }
    let mut pairs = Vec::new();
    for group in groups {
        let mut job = request("check", group.to_vec())?;
        job.timeout = timeout;
        pairs.push(job);
    }
    Ok((timeout, pairs))
}

// A shared build never acquires per-file assumptions. Each case gets a
// new input, proof and import directory and must pass both final audits.
fn batch(build: &Build, start: Instant, timeout: Duration, pairs: &[Request]) -> Report {
    let mut cases = Vec::with_capacity(pairs.len());
    let mut proved = 0;
    for req in pairs {
        let result = match one(build, req) {
            Ok(data) => {
                proved += 1;
                data
            }
            Err(e) => json!({
                "sources":sources(req), "module":req.input.module, "sourceSha256":sha256(&req.input.source),
                "proofFile":req.path, "proofSha256":req.trusted_proof.as_deref().map(sha256),
                "ok":false,"status":"unknown","goal":null,"proofAudit":{},"errors":[e],
            }),
        };
        cases.push(result);
    }
    let ok = !cases.is_empty() && proved == cases.len();
    let mut data = common(build, start, timeout, "batch");
    data["schema"] = json!("js-lean.flow-batch/1");
    data["ok"] = json!(ok);
    data["status"] = json!(if ok { "proved" } else { "unknown" });
    data["summary"] = json!({"total":cases.len(),"proved":proved,"unknown":cases.len()-proved});
    data["cases"] = serde_json::Value::Array(cases);
    Report {
        json: data,
        code: if ok { 0 } else { 2 },
    }
}

fn enable_integers(build: &mut Build) -> Result<()> {
    let inventory = gates(INTEGER_AUDIT)?;
    if !inventory.contains(&INTEGER_GATE) {
        return Err(Error::new("audit", "missing integer model gate"));
    }
    build.add_modules(INTEGER_MODEL, INTEGER_AUDIT, &inventory)
}

fn flow_build(timeout: Duration, integers: bool) -> Result<Build> {
    let mut build = Build::for_modules(timeout, MODEL, AUDIT, &gates(AUDIT)?)?;
    if integers {
        enable_integers(&mut build)?;
    }
    Ok(build)
}

fn infer_request(mut args: Vec<String>) -> Result<(Duration, Snapshot)> {
    let timeout =
        Duration::from_millis(number(&mut args, "--timeout-ms", 90000, 1, 300000)? as u64);
    if let Some(i) = args.iter().position(|s| s == "--json") {
        args.remove(i);
    }
    let src = single_path(&args)?;
    let input = Snapshot {
        module: module_name(src)?.to_owned(),
        source: read(src, inputs::MAX_INPUT)?,
        spec: String::new(),
        paths: None,
    };
    Ok((timeout, input))
}

#[derive(serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct InferredFunction {
    name: String,
    parameters: Vec<String>,
    exported: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    expression: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    body: Option<String>,
}

impl InferredFunction {
    fn valid_display(&self) -> bool {
        let text = match (&self.expression, &self.body) {
            (Some(text), None) | (None, Some(text)) => text,
            _ => return false,
        };
        !text.trim().is_empty()
            && !text.contains("<unsupported>")
            && text.matches('?').count()
                == text.matches(" ? ").count()
                    + 2 * (text.matches(" ??= ").count() + text.matches(" ?? ").count())
            && text.matches(" ? ").count() == text.matches(" : ").count()
    }
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Inference {
    source: String,
    depth: u32,
    functions: Vec<InferredFunction>,
}

fn inference_receipt(output: &str, source: &str) -> Result<(Audit, Inference)> {
    let (lines, echo) = output
        .rsplit_once("\ninferred ")
        .ok_or_else(|| Error::new("audit", "missing inferred functions"))?;
    let audit = lean::audit(lines, INFER_GOALS)?;
    let report: Inference = serde_json::from_str(echo)
        .map_err(|e| Error::new("audit", format!("invalid inference receipt: {e}")))?;
    let mut names = std::collections::BTreeSet::new();
    if report.source != source
        || report.depth == 0
        || report.functions.is_empty()
        || report
            .functions
            .iter()
            .any(|f| f.name.is_empty() || !names.insert(&f.name) || !f.valid_display())
    {
        return Err(Error::new(
            "audit",
            "invalid inferred declarations or source echo",
        ));
    }
    Ok((audit, report))
}

fn infer(build: &Build, input: &Snapshot, start: Instant) -> Result<Report> {
    let input_start = Instant::now();
    let job = build.job(input)?;
    let cwd = job.path();
    bind_sources(build, cwd, input, &[])?;
    let input_ms = input_start.elapsed().as_millis();
    let proof_start = Instant::now();
    compile(build, cwd, "FlowLinkedInput", LINKED_INPUT)?;
    fs::write(cwd.join("FlowInfer.lean"), INFER)?;
    let output = build.lean(cwd, "FlowInfer", &["./FlowInfer.lean"])?;
    let (audit, receipt) = inference_receipt(&output, &input.source)?;
    let proof_ms = proof_start.elapsed().as_millis();
    let mut data = common(build, start, build.timeout, "infer");
    data["ok"] = json!(true);
    data["status"] = json!("proved");
    data["goal"] = json!(INFER_GOAL);
    data["trust"] =
        json!("Only the embedded Lean model and proof run. The JavaScript source is data.");
    data["executedTrustedProof"] = json!(false);
    data["module"] = json!(input.module);
    data["sourceBytes"] = json!(input.source.len());
    data["sourceSha256"] = json!(sha256(&input.source));
    data["proofAudit"] = json!(audit);
    data["inference"] = json!({
        "kind":"bigint-expressions", "checkedUserSpecification":false,
        "syntaxDepth":receipt.depth, "functions":receipt.functions,
        "parameters":"bigint", "extraArguments":"evaluated-before-entry", "heap":"unchanged",
        "completion":"return-or-throw",
        "directCalls":"acyclic-in-module", "argumentEvaluation":"left-to-right",
    });
    data["run"]["inputMs"] = json!(input_ms);
    data["run"]["proofMs"] = json!(proof_ms);
    Ok(Report {
        json: data,
        code: 0,
    })
}

pub fn dispatch(command: &str, mut args: Vec<String>) -> Result<Report> {
    let start = Instant::now();
    if command == "infer" {
        let (timeout, input) = infer_request(args)?;
        let build = flow_build(timeout, true)?;
        return infer(&build, &input, start);
    }
    let integers = if let Some(i) = args.iter().position(|arg| arg == "--integers") {
        if !matches!(command, "check" | "partial" | "refute" | "batch")
            || args.iter().any(|arg| arg == "--with")
        {
            return Err(Error::new(
                "usage",
                "--integers requires single-module check, partial, refute or batch inputs",
            ));
        }
        args.remove(i);
        true
    } else {
        false
    };
    if command == "batch" {
        let (timeout, pairs) = batch_requests(args)?;
        let build = flow_build(timeout, integers)?;
        return Ok(batch(&build, start, timeout, &pairs));
    }
    let req = request(command, args)?;
    let build = flow_build(req.timeout, integers)?;
    single_report(&build, start, command, &req)
}

fn single_report(build: &Build, start: Instant, command: &str, req: &Request) -> Result<Report> {
    let mut data = one(build, req)?;
    let report = common(build, start, req.timeout, command);
    for (k, v) in report.as_object().expect("report object") {
        data[k] = v.clone();
    }
    for k in ["inputMs", "initMs", "proofMs"] {
        let timing = data[k].take();
        data["run"][k] = timing;
        data.as_object_mut().expect("report object").remove(k);
    }
    Ok(Report {
        json: data,
        code: u8::from(req.purpose == Purpose::Refute),
    })
}

pub fn failed(error: Error) -> Report {
    Report {
        code: 2,
        json: json!({
            "schema":SCHEMA, "profile":PROFILE, "mode":"strict-module",
            "ok":false, "status":"unknown", "goal":null, "errors":[error],
            "trust":TRUST, "sandboxed":false, "run":{"threads":1},
            "proofAudit":{}, "modelAudit":{},
        }),
    }
}
