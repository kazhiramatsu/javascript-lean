"""Replay order and public theorem inventory for the preservation proofs.

JInvariant and JPreservation are built in the prerequisite declaration
audit. Case modules depend only on JPreservationAction and can be batched.
"""
from collections import Counter
from pathlib import Path
import argparse

import audit_decls
import preservation_controls as controls
import preservation_window as window
import preservation_global as startup
import preservation_with as with_statement
import preservation_local as local
import preservation_write as writing
import preservation_numeric as numeric

AUDIT = "JPreservationAudit"
CASES = tuple(f"JPreservationCases{i:02}" for i in range(0, 40, 4))
MODULES = (
    "JPreservationCounter", "JPreservationTransfer", "JPreservationAllocation",
    "JPreservationWindow", "JPreservationAction", *CASES, "JPreservationDispatch",
    "JPreservationPredict", "JPreservationAbort", "JPreservationResult",
    "JPreservationAtoms", "JPreservationGet", "JPreservationStatements",
    "JPreservationTrace", "JPreservationSegment", "JPreservationCertified",
    "JPreservationAgreement", "JPreservationWitness", "JPreservationPaired",
    "JPreservationExistence", "JPreservationExt", "JPreservationComplete",
    "JPreservationEquivalence", "JPreservationControl", "JPreservationInspect",
    "JPreservationEffect", "JPreservationFinally", "JPreservationCompose",
    "JPreservationOverride", "JPreservationControlUse",
    "JPreservationBinding", "JPreservationBindOps", "JPreservationBindPlan",
    "JPreservationBindCreate", "JPreservationBindAssign", "JPreservationBindRun",
    "JPreservationBindTyped", "JPreservationBindExists",
    "JPreservationCatchTail", "JPreservationCatchRead", "JPreservationCatchEnter",
    "JPreservationCatchForce", "JPreservationCatchWitness", "JPreservationCatchCompose",
    "JPreservationCatchExample", "JPreservationCatchStores", "JPreservationCatchInitial",
    "JPreservationCatchUse",
    "JPreservationStorage", "JPreservationStorageState",
    "JPreservationShape", "JPreservationShapeSig", "JPreservationShapeWrapper",
    "JPreservationStorageLayout", "JPreservationStorageApply",
    "JPreservationShapeOp", "JPreservationShapeResult", "JPreservationSequence",
    "JPreservationSequenceAbort", "JPreservationSequenceCode", "JPreservationSequenceLast",
    "JPreservationSequenceForce", "JPreservationSequenceCompose",
    "JPreservationLabel", "JPreservationLabelForce", "JPreservationLabelCompose",
    "JPreservationLabelExample", "JPreservationLabelUse",
    "JPreservationBoolean", "JPreservationBranchPlan", "JPreservationBranchAction",
    "JPreservationBranchTrace", "JPreservationBranchPair", "JPreservationBranchTest",
    "JPreservationBranchArms", "JPreservationBranchSelected", "JPreservationBranchCompose",
    "JPreservationBranchExample", "JPreservationBranchUse",
    "JPreservationHeight", "JPreservationLoop", "JPreservationLoopGuards", "JPreservationLoopPost",
    "JPreservationLoopPending", "JPreservationLoopBody", "JPreservationLoopSchedule",
    "JPreservationLoopCount", "JPreservationLoopExample", "JPreservationLoopUse",
    "JPreservationLoopFinite", "JPreservationLoopRecurrent",
    "JPreservationLoopAlways", "JPreservationLoopAlwaysUse",
    "JPreservationProgram", "JPreservationProgramVisit", "JPreservationProgramFinish",
    "JPreservationProgramUse",
    "JPreservationCanonical", "JPreservationCanonicalBranch",
    "JPreservationCanonicalExample", "JPreservationCanonicalUse",
    "JPreservationGlobalView", "JPreservationGlobalSelect", "JPreservationGlobalLayout",
    "JPreservationGlobalOwn",
    "JPreservationGlobalRead", "JPreservationGlobalNext", "JPreservationGlobalHas",
    "JPreservationGlobalEnv", "JPreservationGlobalWitness", "JPreservationGlobalInitial",
    "JPreservationGlobalSetup", "JPreservationGlobalDecl", "JPreservationGlobalProbe",
    "JPreservationGlobalBinding",
    "JPreservationGlobalLaunch", "JPreservationGlobalSingle", "JPreservationGlobalResult",
    "JPreservationGlobalLoop", "JPreservationGlobalUse",
    "JPreservationSeries", "JPreservationSeriesSplit", "JPreservationSeriesMerge",
    "JPreservationSeriesBuild", "JPreservationSeriesPlan", "JPreservationSeriesTail",
    "JPreservationSeriesReady", "JPreservationSeriesExecution",
    "JPreservationSeriesLiteral", "JPreservationSeriesExamples", "JPreservationSeriesUse",
    "JPreservationSeriesAppend", "JPreservationSeriesHandler", "JPreservationSeriesRecords",
    "JPreservationSeriesHandled", "JPreservationSeriesCaught", "JPreservationSeriesHandlerUse",
    "JPreservationCatchUnused", "JPreservationCatchUnusedEffect",
    "JPreservationBridgeValue", "JPreservationBridgeSyntax", "JPreservationBridgeRead",
    "JPreservationBridgeModern", "JPreservationBridgeDriver", "JPreservationBridgeBlocks",
    "JPreservationBridgeLegacy", "JPreservationBridgePrepare", "JPreservationBridgeCompare",
    "JPreservationBridgeTrace", "JPreservationBridgeFile", "JPreservationBridgeExamples",
    "JPreservationBridgeUse",
    "JPreservationBridgeSolo", "JPreservationBridgeSoloRead", "JPreservationBridgeSoloRun",
    "JPreservationBridgeSoloEffect", "JPreservationBridgeSoloInitial", "JPreservationBridgeSoloLink",
    "JPreservationBridgeFragments", "JPreservationBridgeSoloExamples", "JPreservationBridgeSoloUse",
    "JPreservationPostLoop", "JPreservationPostDispatch", "JPreservationPostPending",
    "JPreservationPostBody", "JPreservationPostTest", "JPreservationPostSchedule",
    "JPreservationPostFinite", "JPreservationPostResult",
    "JPreservationBridgePostSyntax", "JPreservationBridgePostRead", "JPreservationBridgePostModern",
    "JPreservationBridgePostLegacy", "JPreservationBridgePostInitial", "JPreservationBridgePostCriterion",
    "JPreservationBridgePostTrace", "JPreservationBridgePostExamples", "JPreservationBridgePostUse",
    "JPreservationBridgeComponent", "JPreservationBridgeGrammar", "JPreservationBridgeOuter",
    "JPreservationBridgeOuterRun", "JPreservationBridgeOuterEffect", "JPreservationBridgeOuterEntry",
    "JPreservationBridgeOuterExamples", "JPreservationBridgeOuterUse",
    "JPreservationSwitch", "JPreservationSwitchInput", "JPreservationSwitchFields",
    "JPreservationSwitchReport", "JPreservationSwitchSearch", "JPreservationSwitchFall",
    "JPreservationSwitchMerge", "JPreservationSwitchFinish", "JPreservationSwitchEntry",
    "JPreservationBridgeMark", "JPreservationBridgeSelector", "JPreservationBridgeSegment",
    "JPreservationBridgeTable", "JPreservationBridgeSearch", "JPreservationBridgeSwitch",
    "JPreservationBridgeSwitchShell", "JPreservationBridgeSwitchModern", "JPreservationBridgeSwitchRead",
    "JPreservationBridgeSwitchExamples", "JPreservationBridgeSwitchUse",
    "JPreservationSwitchDefaultFields", "JPreservationSwitchDefaultFall", "JPreservationSwitchDefaultMerge",
    "JPreservationSwitchDefaultB", "JPreservationSwitchDefaultMatch", "JPreservationSwitchDefaultA",
    "JPreservationSwitchDefaultSelect", "JPreservationSwitchDefaultContinue",
    "JPreservationBridgeDefaultFall", "JPreservationBridgeDefaultAfter", "JPreservationBridgeDefaultWalk",
    "JPreservationBridgeDefaultSearch", "JPreservationBridgeDefaultChoice", "JPreservationBridgeDefaultLayout",
    "JPreservationBridgeDefaultRead", "JPreservationBridgeDefaultExamples", "JPreservationBridgeDefaultUse",
    "JPreservationForInBoundary", "JPreservationForStart", "JPreservationForGuard",
    "JPreservationForReview", "JPreservationForBody", "JPreservationForCorrection",
    "JPreservationForUse",
    "JPreservationBridgeForFrame", "JPreservationBridgeForRun", "JPreservationBridgeForRead",
    "JPreservationBridgeForExamples", "JPreservationBridgeForUse",
    "JPreservationWithView", "JPreservationWithSelect", "JPreservationWithLayout",
    "JPreservationWithChoice", "JPreservationWithConstruct", "JPreservationWithLiteral",
    "JPreservationWithGet", "JPreservationWithConvert", "JPreservationWithReady",
    "JPreservationWithEnvironment", "JPreservationWithCompose",
    "JPreservationBridgeStateful", "JPreservationBridgeStatefulGrammar", "JPreservationBridgeStatefulFile",
    "JPreservationBridgeWithSyntax", "JPreservationBridgeWithLegacy", "JPreservationBridgeWithModern",
    "JPreservationBridgeWithRead", "JPreservationBridgeWithExamples", "JPreservationBridgeWithUse",
    "JPreservationLocalStore", "JPreservationLocalCell", "JPreservationLocalOps",
    "JPreservationLocalView", "JPreservationLocalSelect", "JPreservationLocalQuery",
    "JPreservationLocalRead", "JPreservationLocalWrite", "JPreservationLocalCreate",
    "JPreservationLocalSeed", "JPreservationLocalPlace", "JPreservationLocalPut",
    "JPreservationLocalGet", "JPreservationLocalLaws",
    "JPreservationLocalSearch", "JPreservationLocalPath", "JPreservationLocalResolve",
    "JPreservationLocalFetch",
    "JPreservationLocalEvaluate", "JPreservationLocalTest", "JPreservationLocalPutResult",
    "JPreservationLocalAssignment", "JPreservationLocalStatement", "JPreservationLocalNested",
    "JPreservationLocalDeclItem", "JPreservationLocalDeclInit", "JPreservationLocalDeclList",
    "JPreservationLocalDeclLaws",
    "JPreservationLocalInst", "JPreservationLocalInstall", "JPreservationLocalVariables",
    "JPreservationLocalVarLaws",
    "JPreservationLocalEvalPlan", "JPreservationLocalEvalProbe", "JPreservationLocalEvalBind",
    "JPreservationLocalEvalLaunch",
    "JPreservationLocalEvalLayout", "JPreservationLocalEvalScope", "JPreservationLocalEvalFresh",
    "JPreservationLocalEvalEntry", "JPreservationLocalEvalRun", "JPreservationLocalEvalForce",
    "JPreservationLocalEvalExit", "JPreservationLocalEvalFinish", "JPreservationLocalEvalIntercept",
    "JPreservationLocalEvalProgram",
    "JPreservationLocalEvalText", "JPreservationLocalEvalParsed", "JPreservationLocalEvalCall",
    "JPreservationLocalEvalRoot", "JPreservationLocalEvalReceipt", "JPreservationBridgeEval",
    "JPreservationBridgeEvalRows", "JPreservationBridgeEvalCore", "JPreservationBridgeEvalLink",
    "JPreservationBridgeEvalExamples", "JPreservationBridgeEvalUse",
    "JPreservationForAdvance", "JPreservationForExpression", "JPreservationForInitialize",
    "JPreservationForRound",
    "JPreservationForBinding", "JPreservationForFlip", "JPreservationBridgeMutableSyntax",
    "JPreservationBridgeMutableTree", "JPreservationBridgeMutableRun", "JPreservationBridgeMutablePlan",
    "JPreservationBridgeMutableAnnotation", "JPreservationBridgeMutableFile",
    "JPreservationBridgeMutableWork", "JPreservationBridgeMutableReceipt", "JPreservationBridgeMutableWorld",
    "JPreservationBridgeMutableModern", "JPreservationBridgeMutableRead", "JPreservationBridgeMutableInput",
    "JPreservationBridgeMutablePair", "JPreservationBridgeMutableChain", "JPreservationBridgeMutableEach",
    "JPreservationBridgeMutableEvidence", "JPreservationBridgeMutableExamples", "JPreservationBridgeMutableUse",
    "JPreservationPropertyView", "JPreservationPropertySelect", "JPreservationPropertyField",
    "JPreservationPropertyCan", "JPreservationPropertyPost", "JPreservationPropertyBranch",
    "JPreservationPropertyPut",
    "JPreservationPropertyEdit", "JPreservationPropertyCommit", "JPreservationPropertyRoute",
    "JPreservationPropertyDefine", "JPreservationPropertyAssign", "JPreservationPropertyFrame",
    "JPreservationPropertyOrdinary",
    "JPreservationPropertyRead", "JPreservationPropertyHas", "JPreservationPropertyObject",
    "JPreservationPropertyGet", "JPreservationPropertySet",
    "JPreservationPropertyFresh", "JPreservationPropertyCreate", "JPreservationPropertySeed",
    "JPreservationPropertyTable", "JPreservationPropertyMissing", "JPreservationPropertyCurrent",
    "JPreservationPropertyUpdate", "JPreservationPropertyFlip",
    "JPreservationBridgePersistentStart", "JPreservationBridgePersistentWork", "JPreservationBridgePersistentLabel",
    "JPreservationBridgePersistentModern", "JPreservationBridgePersistentMirror", "JPreservationBridgePersistentInput",
    "JPreservationBridgePersistentPair", "JPreservationBridgePersistentHistory", "JPreservationBridgePersistentEach",
    "JPreservationBridgePersistentEvidence", "JPreservationBridgePersistentExamples", "JPreservationBridgePersistentUse",
    "JPreservationArithmetic", "JPreservationRemainder", "JPreservationArithmeticExamples",
    "JPreservationNumericView", "JPreservationNumericSelect", "JPreservationNumericCast",
    "JPreservationNumericTwice", "JPreservationNumericOpcode", "JPreservationNumericDispatch",
    "JPreservationNumericPairs", "JPreservationNumericApply", "JPreservationNumericResult",
    "JPreservationNumericStore", "JPreservationNumericRead", "JPreservationNumericCompound",
    "JPreservationNumericAccess", "JPreservationNumericGlobal", "JPreservationNumericCounter",
    "JPreservationNumericWhile",
    "JPreservationNumericPrivate", "JPreservationBridgeCountdownSyntax", "JPreservationBridgeCountdownTree",
    "JPreservationBridgeCountdownFile", "JPreservationBridgeCountdownWorld", "JPreservationBridgeCountdownModern",
    "JPreservationBridgeCountdownRead", "JPreservationBridgeCountdownInput", "JPreservationBridgeCountdownCall",
    "JPreservationBridgeCountdownStrict", "JPreservationBridgeCountdownGlobal", "JPreservationBridgeCountdownObserve",
    "JPreservationBridgeCountdownMirror", "JPreservationBridgeCountdownPair", "JPreservationBridgeCountdownHistory",
    "JPreservationBridgeCountdownEach", "JPreservationBridgeCountdownEvidence", "JPreservationBridgeCountdownExamples",
    "JPreservationBridgeCountdownUse",
    "JPreservationNumericOrder", "JPreservationNumericOrderPair", "JPreservationNumericOrderResult",
    "JPreservationNumericEager", "JPreservationNumericCombine", "JPreservationNumericGuard",
    "JPreservationNumericUpdate", "JPreservationNumericStep", "JPreservationNumericUpdateTail",
    "JPreservationNumericUpdateRun", "JPreservationNumericUpdateExpr", "JPreservationNumericIncrement",
    "JPreservationNumericForStart", "JPreservationNumericForStep", "JPreservationNumericForLast",
    "JPreservationNumericForRounds", "JPreservationNumericForFinish",
    "JPreservationBridgeTriedSyntax", "JPreservationBridgeTriedExtend", "JPreservationBridgeTriedHandler",
    "JPreservationBridgeTriedBody", "JPreservationBridgeTriedRun", "JPreservationBridgeTriedAnnotation",
    "JPreservationBridgeTriedFile", "JPreservationBridgeTriedWorld", "JPreservationBridgeTriedBranch",
    "JPreservationBridgeTriedModern", "JPreservationBridgeTriedRead", "JPreservationBridgeTriedInput",
    "JPreservationBridgeTriedCall", "JPreservationBridgeTriedStrict", "JPreservationBridgeTriedGlobal",
    "JPreservationBridgeTriedObserve", "JPreservationBridgeTriedMirror", "JPreservationBridgeTriedPair",
    "JPreservationBridgeTriedHistory", "JPreservationBridgeTriedEach", "JPreservationBridgeTriedEvidence",
    "JPreservationBridgeTriedExamples", "JPreservationBridgeTriedUse",
)


def inventory():
    generated = window.artifacts()
    if tuple(generated) != ("JPreservationAction", *CASES, "JPreservationDispatch"):
        raise ValueError("incomplete constructor coverage modules")
    for unit, source in generated.items():
        if window.read(unit) != source:
            raise ValueError(f"stale {unit}.lean, run preservation_window.py")
    for unit, source in controls.artifacts().items():
        if window.read(unit) != source:
            raise ValueError(f"stale {unit}.lean, run preservation_controls.py")
    for unit, source in startup.artifacts().items():
        if window.read(unit) != source:
            raise ValueError(f"stale {unit}.lean, run preservation_global.py")
    for unit, source in with_statement.artifacts().items():
        if window.read(unit) != source:
            raise ValueError(f"stale {unit}.lean, run preservation_with.py")
    for unit, source in local.artifacts().items():
        if window.read(unit) != source:
            raise ValueError(f"stale {unit}.lean, run preservation_local.py")
    for unit, source in writing.artifacts().items():
        if window.read(unit) != source:
            raise ValueError(f"stale {unit}.lean, run preservation_write.py")
    for unit, source in numeric.artifacts().items():
        if window.read(unit) != source:
            raise ValueError(f"stale {unit}.lean, run preservation_numeric.py")
    # replay.sh builds JArithmetic before JNumbers and hence before the typed rules.
    names = [name for unit in ("JArithmetic", *MODULES) if unit != "JPreservationAction"
             for name in audit_decls.public(unit)]
    if len(names) != len(set(names)):
        raise ValueError("duplicate preservation theorem")
    return names


def render(names):
    return ("".join(f"import {unit}\n" for unit in MODULES)
            + "".join(f"#print axioms {name}\n" for name in names))


def check(audit=None):
    names = inventory()
    if window.read(AUDIT) != render(names):
        raise ValueError(f"stale {AUDIT}.lean")
    if audit is not None and Counter(audit(AUDIT + ".log")) != Counter(names):
        raise ValueError(f"{AUDIT}: nonmatching theorem names")
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("generate", "modules"), nargs="?", default="generate")
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    if opts.check:
        names = check()
    elif opts.command == "modules":
        print(*MODULES, AUDIT, sep="\n")
        return
    else:
        names = inventory()
        Path(AUDIT + ".lean").write_text(render(names), encoding="utf-8")
    print(AUDIT, len(names))


if __name__ == "__main__":
    main()
