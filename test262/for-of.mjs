import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { observer as optionalLoop } from "./optional-loop.mjs";
import { forInScope, forInScopeEval } from "./for-in-scope.mjs";
import { forInHead, forInHeadSloppy } from "./for-in-head.mjs";
import { classicForDeep, classicForDeepSloppy } from "./classic-for-deep.mjs";
import { classicForEmpty, classicForEval, permitsEval as permitsClassicForEval } from "./classic-for-empty.mjs";
import { observer as forInOrder } from "./for-in-order.mjs";
import { observer as forInReturn } from "./for-in-return.mjs";
import { observer as forInGuard } from "./for-in-guard.mjs";
import { observer as forInEval, permitsEval as permitsForInEval } from "./for-in-eval.mjs";
import { observer as forInAccumulate } from "./for-in-accumulate.mjs";
import { observer as classicFor } from "./classic-for.mjs";
import { observer as classicForLabel } from "./classic-for-label.mjs";
import { observer as classicForTrap } from "./classic-for-trap.mjs";
import { observer as classicForUpdate } from "./classic-for-update.mjs";
import { observer as classicForInEval, permitsEval as permitsClassicForInEval } from "./classic-for-in-eval.mjs";
import { observer as classicForCells } from "./classic-for-cells.mjs";
import { observer as classicForCellsEval, permitsEval as permitsClassicForCellsEval } from "./classic-for-cells-eval.mjs";
import { observer as classicForCount } from "./classic-for-count.mjs";
import { observer as classicForContinue } from "./classic-for-continue.mjs";
import { observer as classicForLet } from "./classic-for-let.mjs";
import { observer as whileGuard } from "./while-guard.mjs";
import { observer as whileAbrupt } from "./while-abrupt.mjs";
import { observer as whileLabel } from "./while-label.mjs";
import { observer as whileEval, permitsEval as permitsWhileEval } from "./while-eval.mjs";
import { observer as throwValue } from "./throw-value.mjs";
import { observer as tryLoop } from "./try-loop.mjs";
import { observer as tryFinally } from "./try-finally.mjs";
import { observer as throwAlias } from "./throw-alias.mjs";
import { observer as throwArray } from "./throw-array.mjs";
import { observer as tryForIn } from "./try-for-in.mjs";
import { observer as tryFunction } from "./try-function.mjs";
import { observer as tryBindings } from "./try-bindings.mjs";
import { tryScope, tryScopeEval, permitsEval as permitsTryScopeEval } from "./try-scope.mjs";
import { observer as tryCatch } from "./try-catch.mjs";
import { observer as throwCall } from "./throw-call.mjs";
import { observer as tryReceiver } from "./try-receiver.mjs";
import { observer as tryDelete } from "./try-delete.mjs";
import { observer as tryWith } from "./try-with.mjs";
import { observer as tryErrors } from "./try-errors.mjs";
import { observer as tryCompletion, permitsEval as permitsTryCompletionEval } from "./try-completion.mjs";
import { observer as trySwitch } from "./try-switch.mjs";
import { observer as switchMatch } from "./switch-match.mjs";
import { observer as tryInteger } from "./try-integer.mjs";
import { observer as staticArrow, usingObserver as staticArrowUsing } from "./static-arrow.mjs";
import { switchScope, switchScopeEval, permitsEval as permitsSwitchScopeEval } from "./switch-scope.mjs";
import { observer as ifChoice, evalObserver as ifChoiceEval, permitsEval as permitsIfChoiceEval } from "./if-choice.mjs";
import { observer as letLine } from "./let-line.mjs";
import { observer as labelAwait, yieldObserver as labelYield } from "./label-value.mjs";
import { observer as labelBreak } from "./label-break.mjs";
import { observer as jumpCatch } from "./jump-catch.mjs";
import { observer as jumpLine } from "./jump-line.mjs";
import { observer as jumpSum } from "./jump-sum.mjs";
import { observer as jumpEval, permitsEval as permitsJumpEval } from "./jump-eval.mjs";
import { observer as jumpLet } from "./jump-let.mjs";
import { observer as jumpGroup } from "./jump-group.mjs";
import { observer as jumpBlock } from "./jump-block.mjs";
import { observer as lexicalInit } from "./lexical-init.mjs";
import { observer as lexicalFor } from "./lexical-for.mjs";
import { observer as lexicalSwitch } from "./lexical-switch.mjs";
import { observer as lexicalUpdate } from "./lexical-update.mjs";
import { observer as lexicalShadow } from "./lexical-shadow.mjs";
import { observer as lexicalCapture } from "./lexical-capture.mjs";
import { observer as blockAbrupt } from "./block-abrupt.mjs";
import { observer as returnFlow } from "./return-flow.mjs";
import { lexicalDynamic, lexicalDynamicStrict, lexicalDirectSloppy, lexicalNamesSloppy, verifyEval as verifyLexicalEval } from "./lexical-dynamic.mjs";
import { variableHoist, variableHoistEval, verifyEval as verifyVariableHoistEval } from "./variable-hoist.mjs";
import { variableGlobal, variableGlobalSloppy } from "./variable-global.mjs";
import { observer as withEval, verifyEval as verifyWithEval } from "./with-eval.mjs";
import { withCapture, withCaptureEval, verifyEval as verifyWithCaptureEval } from "./with-capture.mjs";
import { withStatement, withConstructorRejected, withConstructorStrict, verifyEval as verifyWithStrictEval } from "./with-strict.mjs";
import { observer as withTyped } from "./with-typed.mjs";
import { observer as variableFrame } from "./variable-frame.mjs";
import { statementTrail, statementTrailSloppy } from "./statement-trail.mjs";
import { observer as expressionEval, verifyEval as verifyExpressionEval } from "./expression-eval.mjs";
import { observer as annexCatch } from "./annex-catch.mjs";
import { observer as annexForIn } from "./annex-for-in.mjs";
import { observer as annexLabel } from "./annex-label.mjs";
import { observer as annexEval, verifyEval as verifyAnnexEval } from "./annex-eval.mjs";
import { observer as annexConflict, verifyEval as verifyAnnexConflict } from "./annex-conflict.mjs";
import { observer as annexBinding, verifyEval as verifyAnnexBinding } from "./annex-binding.mjs";
import { observer as annexClosure, verifyEval as verifyAnnexClosure } from "./annex-closure.mjs";
import { observer as annexOverwrite, verifyEval as verifyAnnexOverwrite } from "./annex-overwrite.mjs";
import { observer as annexProperty, verifyEval as verifyAnnexProperty } from "./annex-property.mjs";
import { observer as annexResolution, verifyEval as verifyAnnexResolution } from "./annex-resolution.mjs";
import { observer as annexRealm, verifyEval as verifyAnnexRealm } from "./annex-realm.mjs";
import { functionAccess, functionAccessStrict, functionAccessSloppy, verifyEval as verifyFunctionAccess } from "./function-access.mjs";
import { ordinaryNew, ordinaryNewProperty, verifyEval as verifyFunctionNew } from "./ordinary-new.mjs";
import { ordinaryReturn, ordinaryReturnSloppy, verifyEval as verifyFunctionReturn } from "./ordinary-return.mjs";
import { ordinaryAlias, ordinaryAliasSloppy, verifyEval as verifyFunctionAlias } from "./ordinary-alias.mjs";
import { ordinaryResolution, ordinaryResolutionSloppy, verifyEval as verifyFunctionResolution } from "./ordinary-resolution.mjs";
import { ordinaryArgumentsSloppy, ordinaryArguments, verifyEval as verifyCallArguments } from "./ordinary-arguments.mjs";
import { ordinaryCompute, verifyEval as verifyFunctionCompute } from "./ordinary-compute.mjs";
import { ordinaryWithSloppy, verifyEval as verifyCallWith } from "./ordinary-with.mjs";
import { ordinaryDynamicStrict, ordinaryDynamicSloppy, ordinaryDynamic, verifyEval as verifyOrdinaryDynamic } from "./ordinary-dynamic.mjs";
import { literalParamsSloppy, ordinaryParameterSloppy, verifyEval as verifyCallParameter } from "./ordinary-parameter.mjs";
import { ordinaryComparator, verifyEval as verifyCallbackOrder } from "./ordinary-comparator.mjs";
import { ordinarySine, verifyEval as verifySineClosure } from "./ordinary-sine.mjs";
import { evalResult, verifyEval as verifyEvalResult } from "./eval-result.mjs";
import { evalSyntax, verifyEval as verifyEvalSyntax } from "./eval-syntax.mjs";
import { evalStrictnessSloppy, evalStrictnessStrict, evalStrictness, verifyEval as verifyEvalStrictness } from "./eval-strictness.mjs";
import { evalScopes, evalScopesSloppy, evalScopesStrict, verifyEval as verifyEvalScopes } from "./eval-scopes.mjs";
import { evalLexical, verifyEval as verifyEvalLexical } from "./eval-lexical.mjs";
import { evalPreflightSloppy, evalPreflightStrict, evalPreflight, verifyEval as verifyEvalPreflight } from "./eval-preflight.mjs";
import { evalGlobalSloppy, evalGlobal, evalGlobalMultiSloppy, evalGlobalMulti, verifyEval as verifyEvalGlobal } from "./eval-global.mjs";
import { evalCellsSloppy, verifyEval as verifyEvalCells } from "./eval-cells.mjs";
import { evalVisibilitySloppy, evalVisibilityStrict, evalVisibility, verifyEval as verifyEvalVisibility } from "./eval-visibility.mjs";
import { evalMeta, verifyEval as verifyEvalMeta } from "./eval-meta.mjs";
import { evalOtherRealm, verifyEval as verifyEvalOtherRealm } from "./eval-other-realm.mjs";
import { blockBindings } from "./block-bindings.mjs";
import { blockLeave } from "./block-leave.mjs";
import { blockMissing, verifyEval as verifyBlockMissing } from "./block-missing.mjs";
import { blockRedeclare } from "./block-redeclare.mjs";
import { blockKeys } from "./block-keys.mjs";
import { valueChoice } from "./value-choice.mjs";
import { branchValue } from "./branch-value.mjs";
import { branchSyntaxEval, branchSyntax, verifyEval as verifyBranchSyntax } from "./branch-syntax.mjs";
import { chainFlow } from "./chain-flow.mjs";
import { chainKey } from "./chain-key.mjs";
import { chainReceiver } from "./chain-receiver.mjs";
import { chainOperand } from "./chain-operand.mjs";
import { chainEval, verifyEval as verifyChainEval } from "./chain-eval.mjs";
import { chainCall } from "./chain-call.mjs";
import { chainMember } from "./chain-member.mjs";
import { arrowBindings, arrowBindingsSloppy } from "./arrow-bindings.mjs";
import { arrowShape } from "./arrow-shape.mjs";
import { arrowCapture, arrowCaptureSloppy } from "./arrow-capture.mjs";
import { arrowSuper } from "./arrow-super.mjs";
import { arrowEnvironmentSloppy, arrowEnvironment, arrowEnvironmentStrict, verifyEval as verifyArrowEnvironment } from "./arrow-environment.mjs";
import { templateValues, verifyEval as verifyTemplateValues } from "./template-values.mjs";
import { templateExpressions } from "./template-expressions.mjs";
import { templateSteps } from "./template-steps.mjs";
import { templateCache, templateCacheCompile, verifyEval as verifyTemplateCache } from "./template-cache.mjs";
import { templateCacheLoop, templateCacheEval, verifyEval as verifyTemplateCacheLoop } from "./template-cache-loop.mjs";
import { templateCacheRealm, verifyEval as verifyTemplateCacheRealm } from "./template-cache-realm.mjs";
import { templateTags, templateTagsSloppy, templateTagsStrict } from "./template-tags.mjs";
import { templateFlow } from "./template-flow.mjs";
import { templateFrozenSloppy, templateFrozenStrict, templateFrozen, verifyEval as verifyTemplateFrozen } from "./template-frozen.mjs";
import { statementPair } from "./statement-pair.mjs";
import { statementPairEval, verifyEval as verifyStatementPairEval } from "./statement-pair-eval.mjs";
import { literalSpace } from "./literal-space.mjs";
import { computedAsync } from "./computed-async.mjs";
import { computedPower } from "./computed-power.mjs";
import { accessorCapture } from "./accessor-capture.mjs";
import { computedOrder } from "./computed-order.mjs";
import { computedReserved } from "./computed-reserved.mjs";
import { computedAccess } from "./computed-access.mjs";
import { computedHome } from "./computed-home.mjs";
import { computedCoerce } from "./computed-coerce.mjs";
import { computedNumeric } from "./computed-numeric.mjs";
import { relationOrder, relationOrderSloppy } from "./relation-order.mjs";
import { relationCode, verifyEval as verifyRelationCode } from "./relation-code.mjs";
import { relationMethod } from "./relation-method.mjs";
import { relationBrand, relationBrandSloppy } from "./relation-brand.mjs";
import { relationRhs } from "./relation-rhs.mjs";
import { literalMethod, literalMethodSloppy } from "./literal-method.mjs";
import { literalSuper } from "./literal-super.mjs";
import { literalKeys, literalKeysSloppy } from "./literal-keys.mjs";
import { literalProto } from "./literal-proto.mjs";
import { literalWithSloppy } from "./literal-with.mjs";
import { literalCopyProperty, literalCopy } from "./literal-copy.mjs";
import { literalBigInt } from "./literal-bigint.mjs";
import { callMember, callMemberSloppy, verifyEval as verifyCallMember } from "./call-member.mjs";
import { callInvalid, verifyEval as verifyCallInvalid } from "./call-invalid.mjs";
import { newCapture, newCaptureRealm, verifyEval as verifyNewCapture } from "./new-capture.mjs";
import { callActual, verifyEval as verifyCallActual } from "./call-actual.mjs";
import { callOrderSloppy, callOrder, verifyEval as verifyCallOrder } from "./call-order.mjs";
import { evalArguments, verifyEval as verifyEvalArguments } from "./call-eval-arguments.mjs";
import { evalInheritedSloppy, evalInheritedStrict, verifyEval as verifyEvalInherited } from "./call-eval-inherited.mjs";
import { evalForeignSloppy, verifyEval as verifyEvalForeign } from "./call-eval-realm.mjs";
import { callCapture, verifyEval as verifyCallCapture } from "./call-capture.mjs";
import { callBaseSloppy, verifyEval as verifyCallBase } from "./call-base.mjs";
import { referencePrimitiveRealm, referencePrimitive, verifyEval as verifyReferencePrimitive } from "./reference-primitive.mjs";
import { referenceMissing, referenceMissingStrict, verifyEval as verifyReferenceMissing } from "./reference-missing.mjs";
import { referenceDelete, referenceDeleteSloppy, verifyEval as verifyReferenceDelete } from "./reference-delete.mjs";
import { referenceUpdate, verifyEval as verifyReferenceUpdate } from "./reference-update.mjs";
import { referenceVoid, referenceVoidSloppy, verifyEval as verifyReferenceVoid } from "./reference-void.mjs";
import { referenceFields, verifyEval as verifyReferenceFields } from "./reference-fields.mjs";
import { referenceLineage, verifyEval as verifyReferenceLineage } from "./reference-lineage.mjs";
import { referenceCounter, verifyEval as verifyReferenceCounter } from "./reference-counter.mjs";
import { referenceAliases, verifyEval as verifyReferenceAliases } from "./reference-aliases.mjs";
import { accessorBuiltin, verifyEval as verifyAccessorBuiltin } from "./accessor-builtin.mjs";
import { numericGlobals, verifyEval as verifyNumericGlobals } from "./numeric-globals.mjs";
import { numericBinding, numericBindingProperty, verifyEval as verifyNumericBinding } from "./numeric-binding.mjs";
import { numericInput, numericInputNaN, verifyEval as verifyNumericInput } from "./numeric-input.mjs";
import { numericPrefix, verifyEval as verifyNumericPrefix } from "./numeric-prefix.mjs";
import { numericGuards, verifyEval as verifyNumericGuards } from "./numeric-guards.mjs";
import { numericWrappers, verifyEval as verifyNumericWrappers } from "./numeric-wrappers.mjs";
import { numericHooks, verifyEval as verifyNumericHooks } from "./numeric-hooks.mjs";
import { numericSpaces, verifyEval as verifyNumericSpaces } from "./numeric-spaces.mjs";
import { numericUnits, verifyEval as verifyNumericUnits } from "./numeric-units.mjs";
import { uriReject, verifyEval as verifyUriReject } from "./uri-reject.mjs";
import { uriHex, verifyEval as verifyUriHex } from "./uri-hex.mjs";
import { uriBinding, uriBindingProperty, verifyEval as verifyUriBinding } from "./uri-binding.mjs";
import { uriLiteral, verifyEval as verifyUriLiteral } from "./uri-literal.mjs";
import { uriSurrogates, verifyEval as verifyUriSurrogates } from "./uri-surrogates.mjs";
import { uriUnits, uriUnitsRaw, verifyEval as verifyUriUnits } from "./uri-units.mjs";
import { uriHooks, verifyEval as verifyUriHooks } from "./uri-hooks.mjs";
import { uriAscii, verifyEval as verifyUriAscii } from "./uri-ascii.mjs";
import { uriOctets, verifyEval as verifyUriOctets } from "./uri-octets.mjs";
import { scalarArgument, verifyEval as verifyScalarArgument } from "./scalar-argument.mjs";
import { numberSpelling, verifyEval as verifyNumberSpelling } from "./number-spelling.mjs";
import { numberHooks, verifyEval as verifyNumberHooks } from "./number-hooks.mjs";
import { numberBoxed, verifyEval as verifyNumberBoxed } from "./number-boxed.mjs";
import { mathGather, verifyEval as verifyMathGather } from "./math-gather.mjs";
import { mathNaN, verifyEval as verifyMathNaN } from "./math-nan.mjs";
import { mathAngle, verifyEval as verifyMathAngle } from "./math-angle.mjs";
import { mathDual, verifyEval as verifyMathDual } from "./math-dual.mjs";
import { mathRound, verifyEval as verifyMathRound } from "./math-round.mjs";
import { mathScalar, verifyEval as verifyMathScalar } from "./math-scalar.mjs";
import { mathRandom, verifyEval as verifyMathRandom } from "./math-random.mjs";
import { mathHalf, verifyEval as verifyMathHalf } from "./math-half.mjs";
import { whiteScript, whiteScriptEval, verifyEval as verifyWhiteScript } from "./white-script.mjs";
import { directive } from "./directive.mjs";
import { directiveWrite } from "./directive-write.mjs";
import { directiveEval, verifyEval as verifyDirectiveEval } from "./directive-eval.mjs";
import { languageWords, languageWordsSloppy } from "./language-words.mjs";
import { wordTable } from "./word-table.mjs";
import { identifierProps } from "./identifier-props.mjs";
import { lineBreaks } from "./line-breaks.mjs";
import { commentBinding } from "./comment-binding.mjs";
import { callerPolicyStrict, callerPolicy, callerPolicyDynamic, callerLegacy, callerLegacyDynamic, verifyEval as verifyCallerPolicy } from "./caller-policy.mjs";
import { lineEval, verifyEval as verifyLineEval } from "./line-eval.mjs";
import { hashbangEval, verifyEval as verifyHashbangEval } from "./hashbang-eval.mjs";
import { hashbangFunction, verifyEval as verifyHashbangFunction } from "./hashbang-function.mjs";
import { commentUnits, commentUnitsHex, verifyEval as verifyCommentUnits } from "./comment-units.mjs";
import { globalTop, globalTopSloppy, globalTopStrict } from "./global-top.mjs";
import { globalLayer, globalLayerSloppy, verifyEval as verifyGlobalLayer } from "./global-layer.mjs";
import { globalBridge, verifyEval as verifyGlobalBridge } from "./global-bridge.mjs";
import { globalSelected, globalSelectedEval, verifyEval as verifyGlobalSelected } from "./global-selected.mjs";
import { globalHelper, verifyEval as verifyGlobalHelper } from "./global-helper.mjs";
import { identifierWalk, identifierWalkSloppy } from "./identifier-walk.mjs";
import { identifierRead } from "./identifier-read.mjs";
import { callTarget } from "./call-target.mjs";
import { targetLines } from "./target-lines.mjs";
import { targetSuper } from "./target-super.mjs";
import { restArguments } from "./rest-arguments.mjs";
import { restCapture } from "./rest-capture.mjs";
import { restSubclass } from "./rest-subclass.mjs";
import { formalPatterns } from "./formal-patterns.mjs";
import { awaitName } from "./await-name.mjs";
import { derivedThis } from "./derived-this.mjs";
import { derivedReturn } from "./derived-return.mjs";
import { classPromise } from "./async-class-super.mjs";
import { classInnerName } from "./class-inner-name.mjs";
import { classEntry } from "./class-entry.mjs";
import { classPoison } from "./class-poison.mjs";
import { classLabels } from "./class-labels.mjs";
import { classCaptureArgs } from "./class-capture-args.mjs";
import { classForwardArgs } from "./class-forward-args.mjs";
import { simpleFormal } from "./simple-formal.mjs";
import { simpleFormalEval, verifyEval as verifySimpleFormalEval } from "./simple-formal-eval.mjs";
import { immediateCalls } from "./immediate-calls.mjs";
import { scriptReceiver, scriptReceiverSloppy, scriptReceiverDynamic, verifyEval as verifyScriptReceiver } from "./script-receiver.mjs";
import { annexEscape } from "./annex-escape.mjs";
import { annexEscapeScalar } from "./annex-escape-scalar.mjs";
import { annexEscapeSurface, annexEscapeSurfaceProperty } from "./annex-escape-surface.mjs";
import { annexEscapeHooks } from "./annex-escape-hooks.mjs";
import { relationalEffects } from "./relational-effects.mjs";
import { additionPrimitive } from "./addition-primitive.mjs";
import { operatorHooks } from "./operator-hooks.mjs";
import { operatorEval, verifyEval as verifyOperatorEval } from "./operator-eval.mjs";
import { operatorBoxes } from "./operator-boxes.mjs";
import { operatorBoxesDynamic, verifyEval as verifyOperatorBoxesDynamic } from "./operator-boxes-dynamic.mjs";
import { operatorClock } from "./operator-clock.mjs";
import { groupedRef, groupedRefSloppy } from "./grouped-ref.mjs";
import { lineKeyword, lineKeywordIntrinsic, verifyEval as verifyAsyncLines } from "./line-keyword.mjs";
import { operatorReference } from "./operator-reference.mjs";
import { ermStack } from "./erm-stack.mjs";
import { ermLocal, ermLocalCompare } from "./erm-local.mjs";
import { harnessAsyncSelf, harnessAsyncSelfArray, requireAsyncSelfHelpers } from "./harness-async-self.mjs";
import { harnessSelf, requireAssertionHelpers, selfFeatures } from "./harness-self.mjs";
import { harnessArray, requireArrayHelpers, arrayFeatures } from "./harness-array.mjs";
import { harnessProbe, requirePropertyHelpers, probeFeatures } from "./harness-probe.mjs";
import { ermSync } from "./erm-sync.mjs";
import { ermAdopt } from "./erm-adopt.mjs";
import { harnessRestore, restoreFeatures } from "./harness-restore.mjs";
import { ermExceptions } from "./erm-exceptions.mjs";
import { harnessVerify, verifyFeatures } from "./harness-verify.mjs";
import { ermUse } from "./erm-use.mjs";
import { harnessMatrix, matrixFeatures } from "./harness-matrix.mjs";
import { ermCombined } from "./erm-combined.mjs";
import { harnessDeep, requireDeepHelpers, deepFeatures } from "./harness-deep.mjs";
import { requireCatchHelpers, catchFeatures, catchIncludes, harnessCatchDetach, harnessCatchMissing, harnessCatchOrder, harnessCatchTyped } from "./harness-catch.mjs";
import { harnessProxy, requireProxyHelpers } from "./harness-proxy.mjs";
import { harnessTyped, requireTypedHelpers } from "./harness-typed.mjs";
import { harnessRoster, requireRosterHelpers } from "./harness-roster.mjs";
import { harnessColumns, requireColumnHelpers } from "./harness-columns.mjs";
import { requireFactHelpers, factIncludes, harnessFactsHex, harnessFactsNaN, harnessFactsLimit, harnessFactsLocale } from "./harness-facts.mjs";
import { dateOffsetGrid, preflight as verifyDateOffsetGrid } from "./date-offset-grid.mjs";
import { dateFieldThrow, preflight as verifyDateFieldThrow } from "./date-field-throw.mjs";
import { datePeerCopy, preflight as verifyDatePeerCopy } from "./date-peer-copy.mjs";
import { dateDefaultRows, preflight as verifyDateDefaultRows } from "./date-default-rows.mjs";
import { harnessDates, requireHarnessDates } from "./harness-dates.mjs";
import { harnessRelative, requireRelativeHelpers } from "./harness-relative.mjs";
import { harnessConstruct, requireConstructHelpers } from "./harness-construct.mjs";
import { harnessGlobalThis, harnessGlobalIntrinsic, verifyEval as verifyHarnessGlobal } from "./harness-global.mjs";
import { harnessNative, requireNativeHelpers } from "./harness-native.mjs";
import { smCompile, verifyEval as verifySmCompile } from "./sm-compile.mjs";
import { smEvalSyntax, verifyEval as verifySmEvalSyntax } from "./sm-eval-syntax.mjs";
import { smGenerated, smGeneratedSloppy, verifyEval as verifySmGenerated } from "./sm-generated.mjs";
import { smAwaitParams, verifyEval as verifySmAwaitParams } from "./sm-await-params.mjs";
import { smAwaitArrow, verifyEval as verifySmAwaitArrow } from "./sm-await-arrow.mjs";
import { smAsyncConstruct, verifyEval as verifySmAsyncConstruct } from "./sm-async-construct.mjs";
import { smAsyncProperty } from "./sm-async-property.mjs";
import { smAsyncEscape, verifyEval as verifySmAsyncEscape } from "./sm-async-escape.mjs";
import { smAsyncString } from "./sm-async-string.mjs";
import { smDelegate } from "./sm-delegate.mjs";
import { smShell, requireSmShell } from "./sm-shell.mjs";
import { smPoison, requireSmThrows } from "./sm-poison.mjs";
import { smDispatch, requireSmDispatch } from "./sm-dispatch.mjs";
import { smNonObject } from "./sm-non-object.mjs";
import { smBreak } from "./sm-break.mjs";
import { smClose } from "./sm-close.mjs";
import { smPromiseMeta } from "./sm-promise-meta.mjs";
import { smFinally } from "./sm-finally.mjs";
import { smGeneratorObjects } from "./sm-generator-objects.mjs";
import { smYieldIdentifier } from "./sm-yield-identifier.mjs";
import { smGeneratorRows, verifyEval as verifySmGeneratorRows } from "./sm-generator-rows.mjs";
import { smGeneratorSyntax, verifyEval as verifySmGeneratorSyntax } from "./sm-generator-syntax.mjs";
import { smGeneratorRuntime, verifyEval as verifySmGeneratorRuntime } from "./sm-generator-runtime.mjs";
import { smStrictSyntax, verifyEval as verifySmStrictSyntax } from "./sm-strict-syntax.mjs";
import { smStrictControl, verifyEval as verifySmStrictControl } from "./sm-strict-control.mjs";
import { smStrictFormals, verifyEval as verifySmStrictFormals } from "./sm-strict-formals.mjs";
import { smStrictLegacy, verifyEval as verifySmStrictLegacy } from "./sm-strict-legacy.mjs";
import { smStrictPrologue, smStrictPrologueSloppy, verifyEval as verifySmStrictPrologue } from "./sm-strict-prologue.mjs";
import { smStrictStatement, verifyEval as verifySmStrictStatement } from "./sm-strict-statement.mjs";
import { smStrictProperties, verifyEval as verifySmStrictProperties } from "./sm-strict-properties.mjs";
import { smStrictArray, verifyEval as verifySmStrictArray } from "./sm-strict-array.mjs";
import { smStrictShrink } from "./sm-strict-shrink.mjs";
import { smStrictWrites, verifyEval as verifySmStrictWrites } from "./sm-strict-writes.mjs";
import { smStrictLast, verifyEval as verifySmStrictLast } from "./sm-strict-last.mjs";
import { smStrictFrozen, verifyEval as verifySmStrictFrozen } from "./sm-strict-frozen.mjs";
import { smStrictReceiver, smStrictReceiverSloppy } from "./sm-strict-receiver.mjs";
import { smStrictSlots, verifyEval as verifySmStrictSlots } from "./sm-strict-slots.mjs";
import { smStrictPut, smStrictPutSloppy } from "./sm-strict-put.mjs";
import { smStrictGet } from "./sm-strict-get.mjs";
import { smStrictMethod } from "./sm-strict-method.mjs";
import { smStrictBindings, smStrictBindingsSloppy } from "./sm-strict-bindings.mjs";
import { smStrictLength } from "./sm-strict-length.mjs";
import { smStrictRebind, verifyEval as verifySmStrictRebind } from "./sm-strict-rebind.mjs";
import { smStrictEval, verifyEval as verifySmStrictEval } from "./sm-strict-eval.mjs";
import { smStrictOrigin, verifyEval as verifySmStrictOrigin } from "./sm-strict-origin.mjs";
import { smStrictGlobal, verifyEval as verifySmStrictGlobal } from "./sm-strict-global.mjs";
import { smClassLoop } from "./sm-class-loop.mjs";
import { smClassCatch } from "./sm-class-catch.mjs";
import { smFieldBinding, smFieldBindingEval, verifyEval as verifySmFieldBinding } from "./sm-field-binding.mjs";
import { smClassEnvironments, verifyEval as verifySmClassEnvironments } from "./sm-class-environments.mjs";
import { smTargetCall, smTargetCallDynamic, verifyEval as verifySmTargetCall } from "./sm-target-call.mjs";
import { smTargetLexical, verifyEval as verifySmTargetLexical } from "./sm-target-lexical.mjs";
import { smTargetArgs } from "./sm-target-args.mjs";
import { smTargetMethods } from "./sm-target-methods.mjs";
import { smTargetDefaults, verifyEval as verifySmTargetDefaults } from "./sm-target-defaults.mjs";
import { smTargetRealm, verifyEval as verifySmTargetRealm } from "./sm-target-realm.mjs";
import { smArrayTarget } from "./sm-array-target.mjs";
import { smArraySubclass } from "./sm-array-subclass.mjs";
import { smClassDirect } from "./sm-class-direct.mjs";
import { smSuperAccess, verifyEval as verifySmSuperAccess } from "./sm-super-access.mjs";
import { smSuperDelete } from "./sm-super-delete.mjs";
import { smSuperAbsent } from "./sm-super-absent.mjs";
import { smSuperRefusal, smSuperRefusalSloppy } from "./sm-super-refusal.mjs";
import { smSuperIteration } from "./sm-super-iteration.mjs";
import { smSuperUpdate } from "./sm-super-update.mjs";
import { smSuperPattern } from "./sm-super-pattern.mjs";
import { smSuperHome } from "./sm-super-home.mjs";
import { smSuperPrimitive } from "./sm-super-primitive.mjs";
import { smSuperSelect } from "./sm-super-select.mjs";
import { smSuperBypass } from "./sm-super-bypass.mjs";
import { smSuperEval, verifyEval as verifySmSuperEval } from "./sm-super-eval.mjs";
import { smSuperDepth } from "./sm-super-depth.mjs";
import { functionClassThrow, functionClassThrowRealm, preflight as preflightFunctionClassThrow } from "./function-class-throw.mjs";
import { functionProxyThrow, functionProxyThrowRealm, preflight as preflightFunctionProxyThrow } from "./function-proxy-throw.mjs";
import { smSuperProxyChain, verifyEval as verifySmSuperProxyChain } from "./sm-super-proxy-chain.mjs";
import { smClassMembers } from "./sm-class-members.mjs";
import { smClassConstruct } from "./sm-class-construct.mjs";
import { smClassOverwrite, verifyEval as verifySmClassOverwrite } from "./sm-class-overwrite.mjs";
import { smClassLabels } from "./sm-class-labels.mjs";
import { smClassPrototype, verifyEval as verifySmClassPrototype } from "./sm-class-prototype.mjs";
import { smClassInstalled } from "./sm-class-installed.mjs";
import { functionAnonymousBinding, verifyEval as verifyFunctionAnonymousBinding } from "./function-anonymous-binding.mjs";
import { functionEvalWithParam, verifyEval as verifyFunctionEvalWithParam } from "./function-eval-with-param.mjs";
import { functionParameterCuts, verifyEval as verifyFunctionParameterCuts } from "./function-parameter-cuts.mjs";
import { functionEvalDeclaration, verifyEval as verifyFunctionEvalDeclaration } from "./function-eval-declaration.mjs";
import { argumentLengthView } from "./argument-length-view.mjs";
import { functionCallVectors } from "./function-call-vectors.mjs";
import { functionApplyVectors } from "./function-apply-vectors.mjs";
import { functionNameFor, verifyEval as verifyFunctionNameFor } from "./function-name-for.mjs";
import { functionNameBinding, verifyEval as verifyFunctionNameBinding } from "./function-name-binding.mjs";
import { functionNameAssignment, verifyEval as verifyFunctionNameAssignment } from "./function-name-assignment.mjs";
import { functionNameProperty, verifyEval as verifyFunctionNameProperty } from "./function-name-property.mjs";
import { functionNameMethod, verifyEval as verifyFunctionNameMethod } from "./function-name-method.mjs";
import { functionBuiltinPrototype, verifyEval as verifyFunctionBuiltinPrototype } from "./function-builtin-prototype.mjs";
import { functionBuiltinConstruct, verifyEval as verifyFunctionBuiltinConstruct } from "./function-builtin-construct.mjs";
import { argumentIsolation, verifyEval as verifyArgumentIsolation } from "./argument-isolation.mjs";
import { argumentIteratorFrames, preflight as verifyArgumentIteratorFrames } from "./argument-iterator-frames.mjs";
import { functionRestNames, verifyEval as verifyFunctionRestNames } from "./function-rest-names.mjs";
import { functionEarlyEval, functionEarlyEvalSloppy, verifyEval as verifyFunctionEarlyEval } from "./function-early-eval.mjs";
import { smClassProperty } from "./sm-class-property.mjs";
import { smClassStrict } from "./sm-class-strict.mjs";
import { smClassAccessorSyntax, verifyEval as verifySmClassAccessorSyntax } from "./sm-class-accessor-syntax.mjs";
import { smClassText } from "./sm-class-text.mjs";
import { smMethodYield, verifyEval as verifySmMethodYield } from "./sm-method-yield.mjs";
import { smMethodLiteral, verifyEval as verifySmMethodLiteral } from "./sm-method-literal.mjs";
import { smClassHeritage, verifyEval as verifySmClassHeritage } from "./sm-class-heritage.mjs";
import { smClassBound, verifyEval as verifySmClassBound } from "./sm-class-bound.mjs";
import { smClassBuiltins, verifyEval as verifySmClassBuiltins } from "./sm-class-builtins.mjs";
import { smTypedDetach } from "./sm-typed-detach.mjs";
import { smTypedSearch } from "./sm-typed-search.mjs";
import { smTypedBuffer } from "./sm-typed-buffer.mjs";
import { smTypedCoerce } from "./sm-typed-coerce.mjs";
import { smTypedFill } from "./sm-typed-fill.mjs";
import { smTypedReplace } from "./sm-typed-replace.mjs";
import { smTypedSet, smTypedSetDetach } from "./sm-typed-set.mjs";
import { smTypedPoison } from "./sm-typed-poison.mjs";
import { smTypedShell } from "./sm-typed-shell.mjs";
import { smTypedEntry } from "./sm-typed-entry.mjs";
import { smTypedEmpty } from "./sm-typed-empty.mjs";
import { smTypedAccessor, smTypedAccessorRealm } from "./sm-typed-accessor.mjs";
import { smTypedOwn } from "./sm-typed-own.mjs";
import { smTypedClone } from "./sm-typed-clone.mjs";
import { smTypedForeign, verifyEval as verifySmTypedForeign } from "./sm-typed-foreign.mjs";
import { smTypedWrap, verifyEval as verifySmTypedWrap } from "./sm-typed-wrap.mjs";
import { smTypedAcross, verifyEval as verifySmTypedAcross } from "./sm-typed-across.mjs";
import { smTypedCompare } from "./sm-typed-compare.mjs";
import { smTypedBridge } from "./sm-typed-bridge.mjs";
import { smTypedSorted } from "./sm-typed-sorted.mjs";
import { smTypedOffset } from "./sm-typed-offset.mjs";
import { smTypedPoisonBuffer } from "./sm-typed-poison-buffer.mjs";
import { smTypedTies } from "./sm-typed-ties.mjs";
import { smTypedShadow } from "./sm-typed-shadow.mjs";
import { smTypedWalk } from "./sm-typed-walk.mjs";
import { smTypedEnd } from "./sm-typed-end.mjs";
import { smTypedIncludes } from "./sm-typed-includes.mjs";
import { smTypedFind } from "./sm-typed-find.mjs";
import { smTypedRelative } from "./sm-typed-relative.mjs";
import { smTypedReverse } from "./sm-typed-reverse.mjs";
import { smTypedLocate } from "./sm-typed-locate.mjs";
import { smTypedSpecies } from "./sm-typed-species.mjs";
import { smClassEval, verifyEval as verifySmClassEval } from "./sm-class-eval.mjs";
import { smClassArrow } from "./sm-class-arrow.mjs";
import { smClassStash } from "./sm-class-stash.mjs";
import { smSuperDispatch } from "./sm-super-dispatch.mjs";
import { smSuperOrder } from "./sm-super-order.mjs";
import { smSuperProxy } from "./sm-super-proxy.mjs";
import { smSuperSyntax, verifyEval as verifySmSuperSyntax } from "./sm-super-syntax.mjs";
import { smSuperOnce } from "./sm-super-once.mjs";
import { smSuperSpread } from "./sm-super-spread.mjs";
import { smClassReject } from "./sm-class-reject.mjs";
import { smSuperRoute } from "./sm-super-route.mjs";
import { globalVisibility, globalVisibilityEval, verifyEval as verifyGlobalVisibility } from "./global-visibility.mjs";
import { globalPrimitive, globalPrimitiveSloppy, globalPrimitiveStrict, globalPrimitiveEval, verifyEval as verifyGlobalPrimitive } from "./global-primitive.mjs";
import { globalIdentity, globalIdentityStrict, verifyEval as verifyGlobalIdentity } from "./global-identity.mjs";
import { evalBuiltin, evalBuiltinProperty, evalBuiltinPrivate, verifyEval as verifyEvalBuiltin } from "./eval-builtin.mjs";
import { errorRender, verifyEval as verifyErrorRender } from "./error-render.mjs";
import { errorAbrupt, verifyEval as verifyErrorAbrupt } from "./error-abrupt.mjs";
import { errorPrototype, errorPrototypeProperty, verifyEval as verifyErrorPrototype } from "./error-prototype.mjs";
import { errorIdentity, errorIdentityConstructor, errorIdentityCross, errorIdentityDynamic, verifyEval as verifyErrorIdentity } from "./error-identity.mjs";
import { errorCause, errorCauseNative, verifyEval as verifyErrorCause } from "./error-cause.mjs";
import { errorSequence, errorSequenceArray, verifyEval as verifyErrorSequence } from "./error-sequence.mjs";
import { aggregateFields, aggregateFieldsProperty, verifyEval as verifyAggregateFields } from "./aggregate-fields.mjs";
import { aggregateTarget, aggregateTargetEval, verifyEval as verifyAggregateTarget } from "./aggregate-target.mjs";
import { aggregateIter, aggregateIterArray, aggregateIterOrder, verifyEval as verifyAggregateIter } from "./aggregate-iter.mjs";
import { mathSqrt, verifyEval as verifyMathSqrt } from "./math-sqrt.mjs";
import { scalarConstructor, scalarConstructorProbe, scalarConstructorStrict, verifyEval as verifyScalarConstructor } from "./scalar-constructor.mjs";
import { uriWrite, verifyEval as verifyUriWrite } from "./uri-write.mjs";
import { accessorCatalogue, verifyEval as verifyAccessorCatalogue } from "./accessor-catalogue.mjs";
import { objectAttributesSloppy, objectAttributes, verifyEval as verifyObjectAttributes } from "./object-attributes.mjs";
import { operatorTypeof, operatorTypeofFunction, verifyEval as verifyOperatorTypeof } from "./operator-typeof.mjs";
import { evalSpacing, verifyEval as verifyEvalSpacing } from "./eval-spacing.mjs";
import { stringUnits, verifyEval as verifyStringUnits } from "./string-units.mjs";
import { stringLegacySloppy, verifyEval as verifyStringLegacy } from "./string-legacy.mjs";
import { stringLineEval, verifyEval as verifyStringLineEval } from "./string-line-eval.mjs";
import { stringPair, verifyEval as verifyStringPair } from "./string-pair.mjs";
import { equalityHook, verifyEval as verifyEqualityHook } from "./equality-hook.mjs";
import { equalityIdentity, verifyEval as verifyEqualityIdentity } from "./equality-identity.mjs";
import { equalityThrow, verifyEval as verifyEqualityThrow } from "./equality-throw.mjs";
import { equalityEval, verifyEval as verifyEqualityEval } from "./equality-eval.mjs";
import { listActuals, verifyEval as verifyListActuals } from "./list-actuals.mjs";
import { numberGlobals, numberGlobalsSloppy, verifyEval as verifyNumberGlobals } from "./number-globals.mjs";
import { gradualUnderflow, verifyEval as verifyGradualUnderflow } from "./gradual-underflow.mjs";
import { annexBarrier, verifyEval as verifyAnnexBarrier } from "./annex-barrier.mjs";
import { annexScript, verifyEval as verifyAnnexScript } from "./annex-script.mjs";
import { annexParameter, verifyEval as verifyAnnexParameter } from "./annex-parameter.mjs";
import { annexCapture, verifyEval as verifyAnnexCapture } from "./annex-capture.mjs";
import { annexGlobal, verifyEval as verifyAnnexGlobal } from "./annex-global.mjs";
import { annexLocal, annexCollision, verifyEval as verifyAnnexLocal } from "./annex-local.mjs";
import { thisForward, thisForwardSloppy, verifyEval as verifyThisForward } from "./this-forward.mjs";
import { thisNestSloppy, thisNestStrict, verifyEval as verifyThisNest } from "./this-nest.mjs";
import { thisAccessor, thisAccessorStrict, thisAccessorSloppy, verifyEval as verifyThisAccessor } from "./this-accessor.mjs";
import { thisCreatedSloppy, thisCreatedStrict, thisCreated, verifyEval as verifyThisCreated } from "./this-created.mjs";
import { thisDynamicStrict, thisDynamicSloppy, thisDynamic, verifyEval as verifyThisDynamic } from "./this-dynamic.mjs";
import { thisReplace, thisReplaceSloppy, verifyEval as verifyThisReplace } from "./this-replace.mjs";
import { callActivationSloppy, callActivation, callActivationStrict, verifyEval as verifyCallActivation } from "./call-activation.mjs";
import { activationScopeStrict, activationScopeSloppy, verifyEval as verifyActivationScope } from "./activation-scope.mjs";
import { atomicAccessBoth, atomicAccessHelpers, atomicAccessTyped, atomicAccess, verifyEval as verifyAtomicAccess } from "./atomic-access.mjs";
import { atomicCellTyped, atomicCell, verifyEval as verifyAtomicCell } from "./atomic-cell.mjs";
import { atomicReject, verifyEval as verifyAtomicReject } from "./atomic-reject.mjs";
import { atomicWaitGate, verifyEval as verifyAtomicWaitGate } from "./atomic-wait-gate.mjs";
import { bufferMove, verifyEval as verifyBufferMove } from "./buffer-move.mjs";
import { bufferSpecies, verifyEval as verifyBufferSpecies } from "./buffer-species.mjs";
import { bufferSlice, verifyEval as verifyBufferSlice } from "./buffer-slice.mjs";
import { bufferViewTyped, bufferView, verifyEval as verifyBufferView } from "./buffer-view.mjs";
import { bufferBuild, verifyEval as verifyBufferBuild } from "./buffer-build.mjs";
import { bufferTargetEmpty, bufferTarget, verifyEval as verifyBufferTarget } from "./buffer-target.mjs";
import { bufferIndex, verifyEval as verifyBufferIndex } from "./buffer-index.mjs";
import { uint8Hex, uint8HexArray, verifyEval as verifyUint8Hex } from "./uint8-hex.mjs";
import { uint8Guard, uint8GuardConstructor, uint8GuardDetach, verifyEval as verifyUint8Guard } from "./uint8-guard.mjs";
import { uint8Brand, verifyEval as verifyUint8Brand } from "./uint8-brand.mjs";
import { uint8Encode, verifyEval as verifyUint8Encode } from "./uint8-encode.mjs";
import { uint8Decode, uint8DecodeArray, verifyEval as verifyUint8Decode } from "./uint8-decode.mjs";
import { uint8Options, verifyEval as verifyUint8Options } from "./uint8-options.mjs";
import { uint8Factory, verifyEval as verifyUint8Factory } from "./uint8-factory.mjs";
import { uint8Limit, verifyEval as verifyUint8Limit } from "./uint8-limit.mjs";
import { bufferMetaProperties, bufferMeta, verifyEval as verifyBufferMeta } from "./buffer-meta.mjs";
import { bufferSlots, bufferSlotsDetach, verifyEval as verifyBufferSlots } from "./buffer-slots.mjs";
import { bufferResize, bufferUnbound, verifyEval as verifyBufferBoundary } from "./buffer-boundary.mjs";
import { bufferAttempt, bufferAttemptDetach, verifyEval as verifyBufferAttempt } from "./buffer-attempt.mjs";
import { atomicWaitReceiver, atomicWaitReceiverDetach, verifyEval as verifyAtomicWaitReceiver } from "./atomic-wait-receiver.mjs";
import { atomicImmediate, verifyEval as verifyAtomicImmediate } from "./atomic-immediate.mjs";
import { atomicNotify, atomicNotifyNaN, verifyEval as verifyAtomicNotify } from "./atomic-notify.mjs";
import { atomicViews, verifyEval as verifyAtomicViews } from "./atomic-views.mjs";
import { atomicStoreViews, verifyEval as verifyAtomicStoreViews } from "./atomic-store-views.mjs";
import { atomicLockFreeBig, atomicLockFreeStable, verifyEval as verifyAtomicLockFree } from "./atomic-lock-free.mjs";
import { atomicPauseConstructor, atomicPause, verifyEval as verifyAtomicPause } from "./atomic-pause.mjs";
import { observer as forOfAbrupt } from "./for-of-abrupt.mjs";
import { observer as forOfResult } from "./for-of-result.mjs";
import { observer as forOfSuspend } from "./for-of-suspend.mjs";
import { observer as forOfTyped } from "./for-of-typed.mjs";
import { observer as forOfLive } from "./for-of-live.mjs";
import { observer as forOfArguments } from "./for-of-arguments.mjs";
import { observer as forOfArray } from "./for-of-array.mjs";
import { forOfScope, forOfScopeSloppy, forOfScopeEval } from "./for-of-scope.mjs";
import { observer as forOfValues } from "./for-of-values.mjs";
import { observer as forOfAssign } from "./for-of-assign.mjs";
import { observer as forOfResize, verifyResizeHarness } from "./for-of-resize.mjs";
import { observer as forOfUsingDraft, forOfUsingDraftMetadata } from "./for-of-using-draft.mjs";
import { observer as forOfClose } from "./for-of-close.mjs";

// These receipts constrain engine observations. Lean parses the original
// body independently and never reads this index or the expected trace.
const observers = { dateDefaultRows, datePeerCopy, dateFieldThrow, dateOffsetGrid, aggregateIter, aggregateIterArray, aggregateIterOrder, aggregateTarget, aggregateTargetEval, aggregateFields, aggregateFieldsProperty, errorSequence, errorSequenceArray, errorCause, errorCauseNative, errorIdentity, errorIdentityConstructor, errorIdentityCross, errorIdentityDynamic, errorPrototype, errorPrototypeProperty, errorAbrupt, errorRender, evalBuiltin, evalBuiltinProperty, evalBuiltinPrivate, globalIdentity, globalIdentityStrict, globalPrimitive, globalPrimitiveSloppy, globalPrimitiveStrict, globalPrimitiveEval, whiteScript, whiteScriptEval, directive, directiveWrite, directiveEval, languageWords, languageWordsSloppy, wordTable, identifierProps, lineBreaks, commentBinding, callerPolicyStrict, callerPolicy, callerPolicyDynamic, callerLegacy, callerLegacyDynamic, lineEval, hashbangEval, hashbangFunction, commentUnits, commentUnitsHex, globalTop, globalTopSloppy, globalTopStrict, globalLayer, globalLayerSloppy, globalBridge, globalSelected, globalSelectedEval, globalHelper, identifierWalk, identifierWalkSloppy, identifierRead, callTarget, targetLines, targetSuper, restArguments, restCapture, restSubclass, formalPatterns, awaitName, derivedThis, derivedReturn, classPromise, classInnerName, classEntry, classPoison, classLabels, classCaptureArgs, classForwardArgs, simpleFormal, simpleFormalEval, immediateCalls, scriptReceiver, scriptReceiverSloppy, scriptReceiverDynamic, annexEscape, annexEscapeScalar, annexEscapeSurface, annexEscapeSurfaceProperty, annexEscapeHooks, relationalEffects, additionPrimitive, operatorHooks, operatorEval, operatorBoxes, operatorBoxesDynamic, operatorClock, groupedRef, groupedRefSloppy, lineKeyword, lineKeywordIntrinsic, operatorReference, ermStack, ermLocal, ermLocalCompare, harnessAsyncSelf, harnessAsyncSelfArray, harnessSelf, harnessArray, harnessProbe, ermSync, ermAdopt, harnessRestore, ermExceptions, harnessVerify, ermUse, harnessMatrix, ermCombined, harnessDeep, harnessCatchDetach, harnessCatchMissing, harnessCatchOrder, harnessCatchTyped, harnessProxy, harnessTyped, harnessRoster, harnessColumns, harnessFactsHex, harnessFactsNaN, harnessFactsLimit, harnessFactsLocale, harnessDates, harnessRelative, harnessConstruct, harnessGlobalThis, harnessGlobalIntrinsic, harnessNative, smCompile, smEvalSyntax, smGenerated, smGeneratedSloppy, smAwaitParams, smAwaitArrow, smAsyncConstruct, smAsyncProperty, smAsyncEscape, smAsyncString, smDelegate, smShell, smPoison, smDispatch, smNonObject, smBreak, smClose, smPromiseMeta, smFinally, smGeneratorObjects, smYieldIdentifier, smGeneratorRows, smGeneratorSyntax, smGeneratorRuntime, smStrictSyntax, smStrictControl, smStrictFormals, smStrictLegacy, smStrictPrologue, smStrictPrologueSloppy, smStrictStatement, smStrictProperties, smStrictArray, smStrictShrink, smStrictWrites, smStrictLast, smStrictFrozen, smStrictReceiver, smStrictReceiverSloppy, smStrictSlots, smStrictPut, smStrictPutSloppy, smStrictGet, smStrictMethod, smStrictBindings, smStrictBindingsSloppy, smStrictLength, smStrictRebind, smStrictEval, smStrictOrigin, smStrictGlobal, smClassLoop, smClassCatch, smFieldBinding, smFieldBindingEval, smClassEnvironments, smTargetCall, smTargetCallDynamic, smTargetLexical, smTargetArgs, smTargetMethods, smTargetDefaults, smTargetRealm, smArrayTarget, smArraySubclass, smClassDirect, smSuperAccess, smSuperDelete, smSuperAbsent, smSuperRefusal, smSuperRefusalSloppy, smSuperIteration, smSuperUpdate, smSuperPattern, smSuperHome, smSuperPrimitive, smSuperSelect, smSuperBypass, smSuperEval, smSuperDepth, functionClassThrow, functionClassThrowRealm, functionProxyThrow, functionProxyThrowRealm, smSuperProxyChain, smClassMembers, smClassConstruct, smClassOverwrite, smClassLabels, smClassPrototype, smClassInstalled, functionAnonymousBinding, functionEvalWithParam, functionParameterCuts, functionEvalDeclaration, argumentLengthView, functionCallVectors, functionApplyVectors, functionNameFor, functionNameBinding, functionNameAssignment, functionNameProperty, functionNameMethod, functionBuiltinPrototype, functionBuiltinConstruct, argumentIsolation, argumentIteratorFrames, functionRestNames, functionEarlyEval, functionEarlyEvalSloppy, smClassProperty, smClassStrict, smClassAccessorSyntax, smClassText, smMethodYield, smMethodLiteral, smClassHeritage, smClassBound, smClassBuiltins, smTypedDetach, smTypedSearch, smTypedBuffer, smTypedCoerce, smTypedFill, smTypedReplace, smTypedSet, smTypedSetDetach, smTypedPoison, smTypedShell, smTypedEntry, smTypedEmpty, smTypedAccessor, smTypedAccessorRealm, smTypedOwn, smTypedClone, smTypedForeign, smTypedWrap, smTypedAcross, smTypedCompare, smTypedBridge, smTypedSorted, smTypedOffset, smTypedPoisonBuffer, smTypedTies, smTypedShadow, smTypedWalk, smTypedEnd, smTypedIncludes, smTypedFind, smTypedRelative, smTypedReverse, smTypedLocate, smTypedSpecies, smClassEval, smClassArrow, smClassStash, smSuperDispatch, smSuperOrder, smSuperProxy, smSuperSyntax, smSuperOnce, smSuperSpread, smClassReject, smSuperRoute, globalVisibility, globalVisibilityEval, mathSqrt, mathHalf, mathRandom, mathScalar, mathRound, mathDual, mathAngle, mathNaN, mathGather, numberBoxed, numberHooks, numberSpelling, scalarArgument, scalarConstructor, scalarConstructorProbe, scalarConstructorStrict, uriWrite, uriOctets, uriAscii, uriHooks, uriUnits, uriUnitsRaw, uriSurrogates, uriLiteral, uriBinding, uriBindingProperty, uriHex, uriReject, numericUnits, numericSpaces, numericHooks, numericWrappers, numericGuards, numericPrefix, numericInput, numericInputNaN, numericBinding, numericBindingProperty, numericGlobals, uint8Limit, uint8Factory, uint8Options, uint8Decode, uint8DecodeArray, uint8Encode, uint8Brand, uint8Guard, uint8GuardConstructor, uint8GuardDetach, uint8Hex, uint8HexArray, bufferMetaProperties, bufferMeta, bufferIndex, bufferTargetEmpty, bufferTarget, bufferBuild, bufferViewTyped, bufferView, bufferSlice, bufferSpecies, bufferResize, bufferUnbound, bufferAttempt, bufferAttemptDetach, bufferMove, bufferSlots, bufferSlotsDetach, atomicPauseConstructor, atomicPause, atomicLockFreeBig, atomicLockFreeStable, atomicStoreViews, atomicViews, atomicNotify, atomicNotifyNaN, atomicImmediate, atomicWaitReceiver, atomicWaitReceiverDetach, atomicWaitGate, atomicReject, atomicCellTyped, atomicCell, atomicAccessBoth, atomicAccessHelpers, atomicAccessTyped, atomicAccess, activationScopeStrict, activationScopeSloppy, callActivationSloppy, callActivation, callActivationStrict, thisReplace, thisReplaceSloppy, thisDynamicStrict, thisDynamicSloppy, thisDynamic, thisCreatedSloppy, thisCreatedStrict, thisCreated, thisAccessor, thisAccessorStrict, thisAccessorSloppy, thisNestSloppy, thisNestStrict, thisForward, thisForwardSloppy, annexLocal, annexCollision, annexGlobal, annexCapture, annexParameter, annexScript, annexBarrier, gradualUnderflow, numberGlobals, numberGlobalsSloppy, listActuals, equalityEval, equalityThrow, equalityIdentity, equalityHook, stringPair, stringLineEval, stringLegacySloppy, stringUnits, evalSpacing, operatorTypeof, operatorTypeofFunction, objectAttributesSloppy, objectAttributes, accessorCatalogue, accessorBuiltin, referenceAliases, referenceCounter, referenceLineage, referenceFields, referenceVoid, referenceVoidSloppy, referenceUpdate, referenceDelete, referenceDeleteSloppy, referenceMissing, referenceMissingStrict, referencePrimitiveRealm, referencePrimitive, callBaseSloppy, callCapture, evalForeignSloppy, evalInheritedSloppy, evalInheritedStrict, evalArguments, callOrderSloppy, callOrder, callActual, newCapture, newCaptureRealm, callInvalid, callMember, callMemberSloppy, literalBigInt, literalCopyProperty, literalCopy, literalParamsSloppy, literalWithSloppy, literalProto, literalKeys, literalKeysSloppy, literalSuper, literalMethod, literalMethodSloppy, relationRhs, relationBrand, relationBrandSloppy, relationMethod, relationCode, relationOrder, relationOrderSloppy, computedNumeric, computedCoerce, computedHome, computedAccess, computedReserved, computedOrder, accessorCapture, computedPower, computedAsync, literalSpace, statementPairEval, statementPair, templateFrozenSloppy, templateFrozenStrict, templateFrozen, templateFlow, templateTags, templateTagsSloppy, templateTagsStrict, templateCacheRealm, templateCacheLoop, templateCacheEval, templateCache, templateCacheCompile, templateSteps, templateExpressions, templateValues, arrowEnvironmentSloppy, arrowEnvironment, arrowEnvironmentStrict, arrowSuper, arrowCapture, arrowCaptureSloppy, arrowShape, arrowBindings, arrowBindingsSloppy, chainMember, chainCall, chainEval, chainOperand, chainReceiver, chainKey, chainFlow, branchSyntaxEval, branchSyntax, branchValue, valueChoice, blockKeys, blockRedeclare, blockMissing, blockLeave, blockBindings, evalOtherRealm, evalMeta, evalVisibilitySloppy, evalVisibilityStrict, evalVisibility, evalCellsSloppy, evalGlobalSloppy, evalGlobal, evalGlobalMultiSloppy, evalGlobalMulti, evalPreflightSloppy, evalPreflightStrict, evalPreflight, evalLexical, evalScopes, evalScopesSloppy, evalScopesStrict, evalStrictnessSloppy, evalStrictnessStrict, evalStrictness, evalSyntax, evalResult, ordinarySine, ordinaryComparator, ordinaryParameterSloppy, ordinaryDynamicStrict, ordinaryDynamicSloppy, ordinaryDynamic, ordinaryWithSloppy, ordinaryCompute, ordinaryArgumentsSloppy, ordinaryArguments, ordinaryResolution, ordinaryResolutionSloppy, ordinaryAlias, ordinaryAliasSloppy, ordinaryReturn, ordinaryReturnSloppy, ordinaryNew, ordinaryNewProperty, functionAccess, functionAccessStrict, functionAccessSloppy, annexRealm, annexResolution, annexProperty, annexOverwrite, annexClosure, annexBinding, annexConflict, annexEval, annexLabel, annexForIn, annexCatch, expressionEval, statementTrail, statementTrailSloppy, variableFrame, withTyped, withStatement, withConstructorRejected, withConstructorStrict, withCapture, withCaptureEval, withEval, variableGlobal, variableGlobalSloppy, variableHoist, variableHoistEval, lexicalDynamic, lexicalDynamicStrict, lexicalDirectSloppy, lexicalNamesSloppy, returnFlow, blockAbrupt, lexicalCapture, lexicalShadow, lexicalUpdate, lexicalSwitch, lexicalFor, lexicalInit, jumpBlock, jumpGroup, jumpLet, jumpEval, jumpSum, jumpLine, jumpCatch, labelBreak, labelAwait, labelYield, letLine, ifChoice, ifChoiceEval, switchScope, switchScopeEval, staticArrow, staticArrowUsing, tryInteger, switchMatch, trySwitch, tryCompletion, tryErrors, tryWith, tryDelete, tryReceiver, throwCall, tryCatch, tryScope, tryScopeEval, tryBindings, tryFunction, tryForIn, throwArray, throwAlias, tryFinally, tryLoop, throwValue, whileEval, whileLabel, whileAbrupt, whileGuard, classicForLet, classicForContinue, classicForCount, classicForCellsEval, classicForCells, classicForInEval, classicForEmpty, classicForEval, classicForUpdate, classicForDeep, classicForDeepSloppy, classicForTrap, classicForLabel, classicFor, forInAccumulate, forInEval, forInGuard, forInReturn, forInHead, forInHeadSloppy, forInScope, forInScopeEval, forInOrder, optionalLoop, forOfScope, forOfScopeSloppy, forOfScopeEval,
  forOfAbrupt, forOfUsingDraft, forOfResize, forOfAssign, forOfValues, forOfArray, forOfArguments, forOfLive, forOfTyped, forOfSuspend, forOfResult, forOfClose };
const index = new Map();
for (const [profile, observer] of Object.entries(observers)) {
  for (const path of observer.paths) {
    assert.ok(!index.has(path),path);
    index.set(path,profile);
  }
}

export const loopProfileFor = path => index.get(path);
export const forOfProfile = profile => Object.hasOwn(observers,profile);

export function forOfMetadata(row,profile) {
  const { path } = row;
  assert.ok(forOfProfile(profile),path);
  assert.equal(loopProfileFor(path),profile,path);
  const spec = observers[profile].get(path);
  assert.equal(row.sha256,spec.sha256,path);
  if (profile === "harnessArray") assert.deepEqual(row.features,arrayFeatures(path),path);
  if (["ermSync","ermAdopt","ermExceptions","ermUse","ermCombined"].includes(profile)) assert.deepEqual(row.features,["explicit-resource-management"],path);
  if (profile === "harnessProbe") assert.deepEqual(row.features,probeFeatures(path),path);
  if (profile === "harnessRestore") assert.deepEqual(row.features,restoreFeatures(path),path);
  if (profile === "harnessVerify") assert.deepEqual(row.features,verifyFeatures(path),path);
  if (profile === "harnessMatrix") assert.deepEqual(row.features,matrixFeatures(path),path);
  if (profile.startsWith("harnessCatch")) assert.deepEqual(row.features,catchFeatures(path),path);
  if (profile === "harnessProxy") assert.deepEqual(row.features,[],path);
  if (profile === "harnessTyped") assert.deepEqual(row.features,["TypedArray"],path);
  if (profile === "harnessRoster") assert.deepEqual(row.features,["TypedArray"],path);
  if (profile === "harnessColumns") assert.deepEqual(row.features,[],path);
  if (profile.startsWith("harnessFacts")) assert.deepEqual(row.features,[],path);
  if (profile === "dateOffsetGrid") assert.deepEqual(row.features,[],path);
  if (profile === "dateFieldThrow") assert.deepEqual(row.features,[],path);
  if (profile === "datePeerCopy") assert.deepEqual(row.features,[],path);
  if (profile === "dateDefaultRows") assert.deepEqual(row.features,[],path);
  if (profile === "harnessDates") assert.deepEqual(row.features,[],path);
  if (profile === "harnessRelative") assert.deepEqual(row.features,[],path);
  if (profile === "harnessConstruct") assert.deepEqual(row.features,["generators","Reflect.construct"],path);
  if (profile === "harnessGlobalThis" || profile === "harnessGlobalIntrinsic") assert.deepEqual(row.features,[],path);
  if (profile === "harnessNative") assert.deepEqual(row.features,[],path);
  if (profile === "smCompile") assert.deepEqual(row.features,[],path);
  if (profile === "smEvalSyntax") assert.deepEqual(row.features,[],path);
  if (profile === "smGenerated" || profile === "smGeneratedSloppy") assert.deepEqual(row.features,[],path);
  if (profile === "smAwaitParams") assert.deepEqual(row.features,[],path);
  if (profile === "smAwaitArrow") assert.deepEqual(row.features,[],path);
  if (profile === "smAsyncConstruct") assert.deepEqual(row.features,[],path);
  if (profile === "smAsyncEscape") assert.deepEqual(row.features,[],path);
  if (profile === "smDelegate") assert.deepEqual(row.features,[],path);
  if (profile === "smShell") assert.deepEqual(row.features,[],path);
  if (profile === "smPoison") assert.deepEqual(row.features,[],path);
  if (profile === "smDispatch") assert.deepEqual(row.features,[],path);
  if (profile === "smBreak") assert.deepEqual(row.features,[],path);
  if (profile === "smClose") assert.deepEqual(row.features,[],path);
  if (profile === "smGeneratorObjects") assert.deepEqual(row.features,[],path);
  if (profile === "smGeneratorRows") assert.deepEqual(row.features,[],path);
  if (profile === "smGeneratorSyntax") assert.deepEqual(row.features,[],path);
  if (profile === "smGeneratorRuntime") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictSyntax") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictControl") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictFormals") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictLegacy") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictPrologue" || profile === "smStrictPrologueSloppy") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictStatement") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictProperties") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictArray") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictReceiver" || profile === "smStrictReceiverSloppy") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictShrink") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictWrites") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictLast") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictFrozen") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictSlots") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictPut" || profile === "smStrictPutSloppy") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictGet") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictMethod") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictBindings" || profile === "smStrictBindingsSloppy") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictLength") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictRebind") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictEval") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictOrigin") assert.deepEqual(row.features,[],path);
  if (profile === "smStrictGlobal") assert.deepEqual(row.features,[],path);
  if (profile === "smClassLoop") assert.deepEqual(row.features,[],path);
  if (profile === "smClassCatch") assert.deepEqual(row.features,[],path);
  if (profile === "smFieldBinding" || profile === "smFieldBindingEval") assert.deepEqual(row.features,[],path);
  if (profile === "smClassEnvironments") assert.deepEqual(row.features,[],path);
  if (profile === "smTargetCall" || profile === "smTargetCallDynamic") assert.deepEqual(row.features,[],path);
  if (profile === "smTargetLexical") assert.deepEqual(row.features,[],path);
  if (profile === "smTargetArgs") assert.deepEqual(row.features,[],path);
  if (profile === "smTargetMethods") assert.deepEqual(row.features,[],path);
  if (profile === "smTargetDefaults") assert.deepEqual(row.features,[],path);
  if (profile === "smTargetRealm") assert.deepEqual(row.features,[],path);
  if (profile === "smArrayTarget") assert.deepEqual(row.features,[],path);
  if (profile === "smArraySubclass") assert.deepEqual(row.features,[],path);
  if (profile === "smClassDirect") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperAccess") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperDelete") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperAbsent") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperRefusal" || profile === "smSuperRefusalSloppy") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperIteration") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperUpdate") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperPattern") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperHome") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperPrimitive") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperSelect") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperBypass") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperEval") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperDepth") assert.deepEqual(row.features,[],path);
  if (profile === "functionClassThrow") assert.deepEqual(row.features,["class"],path);
  if (profile === "functionClassThrowRealm") assert.deepEqual(row.features,["cross-realm","class"],path);
  if (profile === "functionProxyThrow") assert.deepEqual(row.features,["Proxy"],path);
  if (profile === "functionProxyThrowRealm") assert.deepEqual(row.features,["cross-realm","Proxy"],path);
  if (profile === "smSuperProxyChain") assert.deepEqual(row.features,[],path);
  if (profile === "smClassMembers") assert.deepEqual(row.features,[],path);
  if (profile === "smClassConstruct") assert.deepEqual(row.features,[],path);
  if (profile === "smClassOverwrite") assert.deepEqual(row.features,[],path);
  if (profile === "smClassLabels") assert.deepEqual(row.features,[],path);
  if (profile === "smClassPrototype") assert.deepEqual(row.features,[],path);
  if (profile === "smClassInstalled") assert.deepEqual(row.features,[],path);
  if (profile === "functionAnonymousBinding") assert.deepEqual(row.features,[],path);
  if (profile === "functionEvalWithParam") assert.deepEqual(row.features,[],path);
  if (profile === "functionParameterCuts") assert.deepEqual(row.features,[],path);
  if (profile === "functionEvalDeclaration") assert.deepEqual(row.features,[],path);
  if (profile === "argumentLengthView") assert.deepEqual(row.features,[],path);
  if (profile === "functionCallVectors") assert.deepEqual(row.features,[],path);
  if (profile === "functionApplyVectors") assert.deepEqual(row.features,[],path);
  if (profile === "functionNameFor") assert.deepEqual(row.features,[],path);
  if (profile === "functionNameBinding") assert.deepEqual(row.features,[],path);
  if (profile === "functionNameAssignment") assert.deepEqual(row.features,[],path);
  if (profile === "functionNameProperty") assert.deepEqual(row.features,[],path);
  if (profile === "functionNameMethod") assert.deepEqual(row.features,[],path);
  if (profile === "functionBuiltinPrototype") assert.deepEqual(row.features,[],path);
  if (profile === "functionBuiltinConstruct") assert.deepEqual(row.features,[],path);
  if (profile === "argumentIsolation") assert.deepEqual(row.features,[],path);
  if (profile === "argumentIteratorFrames") assert.deepEqual(row.features,[],path);
  if (profile === "functionRestNames") assert.deepEqual(row.features,[],path);
  if (profile === "functionEarlyEval" || profile === "functionEarlyEvalSloppy") assert.deepEqual(row.features,[],path);
  if (profile === "smClassProperty") assert.deepEqual(row.features,[],path);
  if (profile === "smClassStrict") assert.deepEqual(row.features,[],path);
  if (profile === "smClassAccessorSyntax") assert.deepEqual(row.features,[],path);
  if (profile === "smClassText") assert.deepEqual(row.features,[],path);
  if (profile === "smMethodYield") assert.deepEqual(row.features,[],path);
  if (profile === "smMethodLiteral") assert.deepEqual(row.features,[],path);
  if (profile === "smClassHeritage") assert.deepEqual(row.features,[],path);
  if (profile === "smClassBound") assert.deepEqual(row.features,[],path);
  if (profile === "smClassBuiltins") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedDetach") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedSearch") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedBuffer") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedCoerce") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedFill") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedReplace") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedSet" || profile === "smTypedSetDetach") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedPoison") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedShell") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedEntry") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedEmpty") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedAccessor" || profile === "smTypedAccessorRealm") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedOwn") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedClone") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedForeign") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedWrap") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedAcross") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedCompare") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedBridge") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedSorted") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedOffset") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedPoisonBuffer") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedTies") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedShadow") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedWalk") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedEnd") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedIncludes") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedFind") assert.deepEqual(row.features,["Symbol"],path);
  if (profile === "smTypedRelative") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedReverse") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedLocate") assert.deepEqual(row.features,[],path);
  if (profile === "smTypedSpecies") assert.deepEqual(row.features,[],path);
  if (profile === "smClassEval") assert.deepEqual(row.features,[],path);
  if (profile === "smClassArrow") assert.deepEqual(row.features,[],path);
  if (profile === "smClassStash") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperDispatch") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperOrder") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperProxy") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperSyntax") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperOnce") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperSpread") assert.deepEqual(row.features,[],path);
  if (profile === "smClassReject") assert.deepEqual(row.features,[],path);
  if (profile === "smSuperRoute") assert.deepEqual(row.features,[],path);
  if (profile === "harnessDeep") assert.deepEqual(row.features,deepFeatures(path),path);
  if (profile === "harnessSelf") assert.deepEqual(row.features,selfFeatures(path),path);
  if (profile === "forOfUsingDraft") forOfUsingDraftMetadata(row,profile);
  const sloppy = ["functionNameAssignment","functionNameFor","functionApplyVectors","functionCallVectors","functionEvalWithParam","argumentIsolation","argumentIteratorFrames","functionRestNames","functionEarlyEvalSloppy","smSuperRefusalSloppy","smStrictBindingsSloppy","smStrictPutSloppy","smStrictReceiverSloppy","smStrictShrink","smStrictPrologueSloppy","smGeneratorSyntax","smYieldIdentifier","smGeneratedSloppy","groupedRefSloppy","scriptReceiverSloppy","simpleFormalEval","simpleFormal","callerPolicy","callerPolicyDynamic","callerLegacy","callerLegacyDynamic","identifierWalkSloppy","globalLayerSloppy","globalTopSloppy","languageWordsSloppy","directiveEval","directiveWrite","directive","globalPrimitiveSloppy","annexLocal","annexCollision","forOfArguments","forOfScopeSloppy","forOfScopeEval","forInHeadSloppy","classicForDeepSloppy","classicForCellsEval","classicForLet","tryScopeEval","tryReceiver","tryDelete","tryWith","switchScopeEval","letLine","labelYield","lexicalDirectSloppy","lexicalNamesSloppy","variableHoistEval","variableGlobalSloppy","withEval","withCapture","withCaptureEval","withStatement","withConstructorRejected","withTyped","statementTrailSloppy","annexForIn","annexLabel","annexScript","annexParameter","annexCapture","annexGlobal","annexBarrier","annexEval","annexConflict","annexBinding","annexClosure","annexOverwrite","annexProperty","annexResolution","functionAccessSloppy","ordinaryReturnSloppy","ordinaryAliasSloppy","ordinaryResolutionSloppy","ordinaryArgumentsSloppy","ordinaryWithSloppy","ordinaryDynamicSloppy","ordinaryParameterSloppy","evalStrictnessSloppy","evalScopesSloppy","evalPreflightSloppy","evalGlobalSloppy","evalGlobalMultiSloppy","evalCellsSloppy","evalVisibilitySloppy","arrowBindingsSloppy","arrowCaptureSloppy","arrowEnvironmentSloppy","templateTagsSloppy","templateFrozenSloppy","relationOrderSloppy","relationBrandSloppy","literalMethodSloppy","literalKeysSloppy","literalWithSloppy","literalParamsSloppy","callMemberSloppy","callOrderSloppy","evalInheritedSloppy","evalForeignSloppy","callBaseSloppy","referenceDeleteSloppy","referenceVoidSloppy","objectAttributesSloppy","stringLegacySloppy","numberGlobalsSloppy","thisForwardSloppy","thisNestSloppy","thisAccessorSloppy","thisCreatedSloppy","thisDynamicSloppy","thisReplaceSloppy","callActivationSloppy","activationScopeSloppy","forInScopeEval"].includes(profile);
  const strict = profile === "callerPolicyStrict" || profile === "globalTopStrict" || profile === "globalIdentityStrict" || profile === "globalPrimitiveStrict" || profile === "scalarConstructorStrict" || profile === "activationScopeStrict" || profile === "callActivationStrict" || profile === "thisDynamicStrict" || profile === "thisCreatedStrict" || profile === "thisAccessorStrict" || profile === "thisNestStrict" || profile === "referenceMissingStrict" || profile === "evalInheritedStrict" || profile === "templateFrozenStrict" || profile === "templateTagsStrict" || profile === "arrowEnvironmentStrict" || profile === "evalVisibilityStrict" || profile === "evalPreflightStrict" || profile === "evalScopesStrict" || profile === "evalStrictnessStrict" || profile === "ordinaryDynamicStrict" || profile === "functionAccessStrict" || profile === "lexicalDynamicStrict" || profile === "withConstructorStrict";
  const flags = ["annexScript","annexParameter","annexCapture","annexGlobal","annexBarrier","annexEval","annexConflict","annexBinding","annexClosure","annexOverwrite","annexProperty"].includes(profile) ? ["generated","noStrict"] :
    profile === "computedAsync" || profile === "computedPower" || profile === "accessorCapture" || ["literalSpace","statementPair","statementPairEval"].includes(profile) ? ["generated"] :
    profile === "blockRedeclare" && spec.generated ? ["generated"] :
    profile === "switchScope" && spec.kind === "bare" ? ["generated"] :
    sloppy ? ["noStrict"] : strict ? ["onlyStrict"] : [];
  if (["evalBuiltin","evalBuiltinProperty","evalBuiltinPrivate"].includes(profile))
    assert.deepEqual(row.features,profile === "evalBuiltinPrivate" ? ["class-fields-private"] : [],path);
  if (["callerPolicyStrict","callerPolicy","callerPolicyDynamic","callerLegacy","callerLegacyDynamic"].includes(profile))
    assert.deepEqual(row.features,profile.startsWith("callerLegacy") ? ["caller"] : [],path);
  const includes = profile === "aggregateIterOrder" ? ["promiseHelper.js"] :
    profile === "restCapture" ? ["compareArray.js"] :
    profile === "restSubclass" ? ["compareArray.js"] :
    profile === "classCaptureArgs" ? ["compareArray.js"] :
    profile === "ermStack" ? ["propertyHelper.js"] :
    profile === "ermLocalCompare" ? ["compareArray.js"] :
    profile === "harnessArray" ? ["compareArray.js"] :
    profile === "harnessProbe" ? ["propertyHelper.js"] :
    profile === "ermSync" ? ["compareArray.js"] :
    profile === "ermAdopt" ? ["compareArray.js"] :
    profile === "harnessRestore" ? ["propertyHelper.js"] :
    profile === "harnessVerify" ? ["propertyHelper.js"] :
    profile === "ermUse" ? ["compareArray.js"] :
    profile === "harnessAsyncSelf" ? ["asyncHelpers.js"] :
    profile === "harnessAsyncSelfArray" ? ["asyncHelpers.js","compareArray.js"] :
    profile === "harnessMatrix" ? ["propertyHelper.js"] :
    profile === "ermCombined" ? ["compareArray.js"] :
    profile.startsWith("harnessCatch") ? catchIncludes(path) :
    profile.startsWith("harnessFacts") ? factIncludes(path) :
    profile === "harnessGlobalThis" ? ["fnGlobalObject.js"] :
    profile === "harnessGlobalIntrinsic" ? ["wellKnownIntrinsicObjects.js"] :
    profile === "smDelegate" ? ["deepEqual.js"] :
    profile === "smShell" ? ["sm/non262-generators-shell.js"] :
    profile === "smPoison" ? ["sm/assertThrowsValue.js"] :
    profile === "smDispatch" ? ["sm/assertThrowsValue.js","sm/non262-generators-shell.js"] :
    profile === "smBreak" ? ["sm/assertThrowsValue.js"] :
    profile === "smClose" ? ["sm/assertThrowsValue.js"] :
    profile === "smGeneratorObjects" ? ["compareArray.js"] :
    profile === "smGeneratorSyntax" ? ["sm/non262-generators-shell.js"] :
    profile === "smGeneratorRuntime" ? ["compareArray.js"] :
    profile === "smStrictSyntax" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictControl" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictFormals" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictLegacy" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictStatement" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictProperties" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictArray" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictShrink" ? ["compareArray.js"] :
    profile === "smStrictWrites" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictLast" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictFrozen" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictSlots" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictGet" ? [] :
    profile === "smStrictMethod" ? [] :
    profile === "smStrictLength" ? [] :
    profile === "smStrictRebind" ? [] :
    profile === "smStrictEval" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictOrigin" ? ["sm/non262-strict-shell.js"] :
    profile === "smStrictGlobal" ? ["sm/non262-strict-shell.js"] :
    profile === "smClassLoop" ? [] :
    profile === "smClassCatch" ? [] :
    profile === "smFieldBinding" || profile === "smFieldBindingEval" ? [] :
    profile === "smClassEnvironments" ? [] :
    profile === "smTargetCall" || profile === "smTargetCallDynamic" ? [] :
    profile === "smTargetLexical" ? [] :
    profile === "smTargetArgs" ? [] :
    profile === "smTargetMethods" ? [] :
    profile === "smTargetDefaults" ? [] :
    profile === "smTargetRealm" ? [] :
    profile === "smArrayTarget" ? [] :
    profile === "smArraySubclass" ? [] :
    profile === "smClassDirect" ? [] :
    profile === "smSuperAccess" ? [] :
    profile === "smSuperDelete" ? [] :
    profile === "smSuperAbsent" ? [] :
    profile === "smSuperRefusal" || profile === "smSuperRefusalSloppy" ? [] :
    profile === "smSuperIteration" ? [] :
    profile === "smSuperUpdate" ? [] :
    profile === "smSuperPattern" ? ["compareArray.js"] :
    profile === "smSuperHome" ? ["compareArray.js"] :
    profile === "smSuperPrimitive" ? [] :
    profile === "smSuperSelect" ? [] :
    profile === "smSuperBypass" ? [] :
    profile === "smSuperEval" ? [] :
    profile === "smSuperDepth" ? [] :
    profile === "functionClassThrow" || profile === "functionClassThrowRealm" ? [] :
    profile === "functionProxyThrow" || profile === "functionProxyThrowRealm" ? [] :
    profile === "smSuperProxyChain" ? [] :
    profile === "smClassMembers" ? [] :
    profile === "smClassConstruct" ? [] :
    profile === "smClassOverwrite" ? [] :
    profile === "smClassLabels" ? [] :
    profile === "smClassPrototype" ? ["deepEqual.js"] :
    profile === "smClassInstalled" ? ["deepEqual.js"] :
    profile === "functionAnonymousBinding" ? [] :
    profile === "functionEvalWithParam" ? [] :
    profile === "functionParameterCuts" ? [] :
    profile === "functionEvalDeclaration" ? [] :
    profile === "argumentLengthView" ? [] :
    profile === "functionCallVectors" ? [] :
    profile === "functionApplyVectors" ? [] :
    profile === "functionNameFor" ? [] :
    profile === "functionNameBinding" ? [] :
    profile === "functionNameAssignment" ? [] :
    profile === "functionNameProperty" ? [] :
    profile === "functionNameMethod" ? [] :
    profile === "functionBuiltinPrototype" ? ["nativeErrors.js"] :
    profile === "functionBuiltinConstruct" ? ["nativeErrors.js"] :
    profile === "argumentIsolation" ? ["compareArray.js"] :
    profile === "argumentIteratorFrames" ? ["deepEqual.js"] :
    profile === "functionRestNames" ? [] :
    profile === "functionEarlyEval" || profile === "functionEarlyEvalSloppy" ? [] :
    profile === "smClassProperty" ? [] :
    profile === "smClassStrict" ? [] :
    profile === "smClassAccessorSyntax" ? [] :
    profile === "smClassText" ? [] :
    profile === "smMethodYield" ? [] :
    profile === "smMethodLiteral" ? [] :
    profile === "smClassHeritage" ? [] :
    profile === "smClassBound" ? [] :
    profile === "smClassBuiltins" ? [] :
    profile === "smTypedDetach" ? ["detachArrayBuffer.js"] :
    profile === "smTypedSearch" ? [] :
    profile === "smTypedBuffer" ? [] :
    profile === "smTypedCoerce" ? [] :
    profile === "smTypedFill" ? ["detachArrayBuffer.js"] :
    profile === "smTypedReplace" ? ["detachArrayBuffer.js"] :
    profile === "smTypedSet" || profile === "smTypedSetDetach" ? (profile === "smTypedSetDetach" ? ["detachArrayBuffer.js"] : []) :
    profile === "smTypedPoison" ? ["detachArrayBuffer.js"] :
    profile === "smTypedShell" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedEntry" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedEmpty" ? ["sm/non262-TypedArray-shell.js","detachArrayBuffer.js"] :
    profile === "smTypedAccessor" ? [] :
    profile === "smTypedAccessorRealm" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedOwn" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedClone" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedForeign" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedWrap" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedAcross" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedCompare" ? [] :
    profile === "smTypedBridge" ? ["compareArray.js"] :
    profile === "smTypedSorted" ? [] :
    profile === "smTypedOffset" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedPoisonBuffer" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedTies" ? [] :
    profile === "smTypedShadow" ? [] :
    profile === "smTypedWalk" ? ["sm/non262-TypedArray-shell.js","deepEqual.js"] :
    profile === "smTypedEnd" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedIncludes" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedFind" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedRelative" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedReverse" ? ["sm/non262-TypedArray-shell.js","deepEqual.js"] :
    profile === "smTypedLocate" ? ["sm/non262-TypedArray-shell.js"] :
    profile === "smTypedSpecies" ? ["sm/non262-TypedArray-shell.js","deepEqual.js"] :
    profile === "smClassEval" ? [] :
    profile === "smClassArrow" ? [] :
    profile === "smClassStash" ? [] :
    profile === "smSuperDispatch" ? [] :
    profile === "smSuperOrder" ? [] :
    profile === "smSuperProxy" ? [] :
    profile === "smSuperSyntax" ? [] :
    profile === "smSuperOnce" ? [] :
    profile === "smSuperSpread" ? [] :
    profile === "smClassReject" ? [] :
    profile === "smSuperRoute" ? [] :
    profile === "harnessDeep" ? ["deepEqual.js"] :
    profile === "harnessProxy" ? ["proxyTrapsHelper.js"] :
    profile === "harnessTyped" ? ["testTypedArray.js"] :
    profile === "harnessRoster" ? ["compareArray.js","testTypedArray.js"] :
    profile === "harnessColumns" ? ["byteConversionValues.js"] :
    profile === "dateOffsetGrid" ? ["sm/non262-Date-shell.js"] :
    profile === "dateFieldThrow" ? [] :
    profile === "datePeerCopy" ? [] :
    profile === "dateDefaultRows" ? [] :
    profile === "harnessDates" ? ["dateConstants.js"] :
    profile === "harnessRelative" ? ["assertRelativeDateMs.js"] :
    profile === "harnessConstruct" ? ["isConstructor.js"] :
    profile === "harnessNative" ? ["nativeFunctionMatcher.js"] :
    profile === "aggregateIterArray" ? ["compareArray.js"] :
    profile === "lineKeywordIntrinsic" ? ["wellKnownIntrinsicObjects.js"] :
    profile === "globalHelper" || profile === "aggregateFieldsProperty" ? ["propertyHelper.js"] :
    profile === "errorSequenceArray" ? ["compareArray.js"] :
    profile === "errorCauseNative" ? ["propertyHelper.js","nativeErrors.js"] :
    profile === "errorCause" ? ["propertyHelper.js"] :
    profile === "errorIdentityConstructor" ? ["isConstructor.js"] :
    profile === "errorPrototypeProperty" ? ["propertyHelper.js"] :
    profile === "evalBuiltinProperty" ? ["propertyHelper.js"] :
    profile === "mathHalf" ? ["byteConversionValues.js"] :
    profile === "scalarConstructorProbe" || profile === "scalarConstructorStrict" ? ["propertyHelper.js"] :
    profile === "atomicPause" ? [] :
    profile === "atomicPauseConstructor" ? ["isConstructor.js"] :
    profile === "atomicLockFreeStable" ? [] :
    profile === "bufferViewTyped" || profile === "atomicLockFreeBig" ? ["testTypedArray.js"] :
    profile === "atomicStoreViews" ? ["testAtomics.js","testTypedArray.js"] :
    profile === "atomicViews" ? ["testAtomics.js","testTypedArray.js"] :
    profile === "numericInputNaN" || profile === "atomicNotifyNaN" ? ["nans.js"] :
    profile === "bufferAttemptDetach" || profile === "bufferSlotsDetach" || profile === "atomicWaitReceiverDetach" ? ["detachArrayBuffer.js"] :
    profile === "atomicReject" ? ["testTypedArray.js"] :
    profile === "atomicCellTyped" ? ["testTypedArray.js"] :
    profile === "atomicAccessTyped" ? ["testTypedArray.js"] :
    profile === "atomicAccessHelpers" ? ["testAtomics.js"] :
    profile === "atomicAccessBoth" ? ["testAtomics.js","testTypedArray.js"] :
    profile === "commentUnitsHex" ? ["decimalToHexString.js"] :
    profile === "annexGlobal" ? ["fnGlobalObject.js","propertyHelper.js"] :
    profile === "uint8HexArray" ? ["compareArray.js"] :
    profile === "uint8GuardConstructor" ? ["isConstructor.js"] :
    profile === "uint8GuardDetach" ? ["detachArrayBuffer.js"] :
    profile === "uint8Brand" ? ["testTypedArray.js"] :
    profile === "uint8DecodeArray" ? ["compareArray.js"] :
    profile === "uint8Options" ? ["compareArray.js"] :
    profile === "literalCopy" ? ["compareArray.js"] :
    profile === "literalCopyProperty" ? ["compareArray.js","propertyHelper.js"] :
    profile === "computedCoerce" ? ["compareArray.js"] :
    profile === "computedOrder" ? ["compareArray.js"] :
    profile === "bufferMetaProperties" || profile === "templateFrozen" ? ["propertyHelper.js"] :
    profile === "evalGlobal" ? ["propertyHelper.js"] :
    profile === "evalGlobalSloppy" ? ["propertyHelper.js"] :
    profile === "uriWrite" || profile === "uriOctets" || profile === "uriAscii" || profile === "uriUnitsRaw" || profile === "uriSurrogates" || profile === "uriReject" || profile === "numericUnits" ? ["decimalToHexString.js"] :
    profile === "uriBindingProperty" || profile === "numericBindingProperty" ? ["propertyHelper.js"] :
    profile === "ordinaryNewProperty" ? ["propertyHelper.js"] :
    profile === "annexEscapeSurface" ? ["isConstructor.js"] :
    profile === "annexEscapeSurfaceProperty" ? ["propertyHelper.js"] :
    profile === "annexProperty" ? ["fnGlobalObject.js","propertyHelper.js"] :
    profile === "annexOverwrite" ? ["fnGlobalObject.js"] :
    profile === "forOfResize" ? ["compareArray.js","resizableArrayBufferUtils.js"] :
    ["forInOrder","classicForContinue"].includes(profile) ? ["compareArray.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,flags,includes,sloppy ? ["sloppy"] : strict ? ["strict"] : ["sloppy","strict"],
      ["assert.js","sta.js",...includes]],path);
  return spec;
}

export function forOfPlan(row,source,profile,harness) {
  const spec = forOfMetadata(row,profile);
  if (profile === "harnessArray") requireArrayHelpers(harness);
  if (profile === "harnessProbe") requirePropertyHelpers(harness);
  if (profile === "harnessRestore") requirePropertyHelpers(harness);
  if (profile === "harnessVerify") requirePropertyHelpers(harness);
  if (profile === "harnessMatrix") requirePropertyHelpers(harness);
  if (profile.startsWith("harnessCatch")) requireCatchHelpers(harness,row.path);
  if (profile === "harnessProxy") requireProxyHelpers(harness);
  if (profile === "harnessTyped") requireTypedHelpers(harness);
  if (profile === "harnessRoster") requireRosterHelpers(harness);
  if (profile === "harnessColumns") requireColumnHelpers(harness);
  if (profile.startsWith("harnessFacts")) requireFactHelpers(harness,row.path);
  if (profile === "harnessDates") requireHarnessDates(harness);
  if (profile === "harnessRelative") requireRelativeHelpers(harness);
  if (profile === "harnessConstruct") requireConstructHelpers(harness);
  if (profile === "harnessNative") requireNativeHelpers(harness);
  if (profile === "smDelegate") requireDeepHelpers(harness);
  if (profile === "smShell") requireSmShell(harness);
  if (profile === "smPoison") requireSmThrows(harness);
  if (profile === "smDispatch") requireSmDispatch(harness);
  if (profile === "smBreak") requireSmThrows(harness);
  if (profile === "smClose") requireSmThrows(harness);
  if (profile === "smGeneratorObjects") requireArrayHelpers(harness);
  if (row.includes.includes("sm/non262-TypedArray-shell.js")) {
    requireAssertionHelpers(harness);
    assert.equal(createHash("sha256").update(harness.get("sm/non262-TypedArray-shell.js")).digest("hex"),
      "3798d277ac8f105b65ad26602b500b497af7f3361fd14a169c58a601c605bb2e",row.path);
  }
  if (profile === "smGeneratorSyntax") requireSmShell(harness);
  if (profile === "smGeneratorRuntime") requireArrayHelpers(harness);
  if (profile === "harnessDeep") requireDeepHelpers(harness);
  if (profile === "harnessSelf") requireAssertionHelpers(harness);
  if (profile === "harnessAsyncSelf" || profile === "harnessAsyncSelfArray")
    requireAsyncSelfHelpers(harness,profile === "harnessAsyncSelfArray");
  assert.equal(createHash("sha256").update(source).digest("hex"),spec.sha256,row.path);
  // Only the foreign constructor realm compiles the pinned source.
  if (profile === "functionClassThrow" || profile === "functionClassThrowRealm") assert.equal(preflightFunctionClassThrow(row,profile,harness),true,row.path);
  if (profile === "functionProxyThrow" || profile === "functionProxyThrowRealm") assert.equal(preflightFunctionProxyThrow(row,profile,harness),true,row.path);
  if (profile === "smSuperProxyChain") assert.equal(verifySmSuperProxyChain(row,profile,harness),true,row.path);
  if (profile === "smTypedForeign") assert.equal(verifySmTypedForeign(row,profile,harness),true,row.path);
  if (profile === "argumentIteratorFrames") assert.equal(verifyArgumentIteratorFrames(row,profile,harness),true,row.path);
  if (profile === "smTypedWrap") assert.equal(verifySmTypedWrap(row,profile,harness),true,row.path);
  if (profile === "smTypedAcross") assert.equal(verifySmTypedAcross(row,profile,harness),true,row.path);
  if (profile === "smTargetRealm") assert.equal(verifySmTargetRealm(row,profile,harness),true,row.path);
  const observe = (ctx,mode) => observers[profile].monitor(ctx,row,mode,spec,source);
  // Pinned scripts use direct eval. A separate pinned helper creates
  // the TypedArray subclass constructors with Function. Authenticate its
  // entire ordered harness before creating a realm that permits strings.
  observe.strings = verifyVariableHoistEval(row,profile,harness) ||
    verifyWithEval(row,profile,harness) ||
    verifyWithCaptureEval(row,profile,harness) ||
    verifyWithStrictEval(row,profile,harness) ||
    verifyExpressionEval(row,profile,harness) ||
    verifyAnnexEval(row,profile,harness) ||
    verifyAnnexConflict(row,profile,harness) ||
    verifyAnnexBinding(row,profile,harness) ||
    verifyAnnexClosure(row,profile,harness) ||
    verifyAnnexOverwrite(row,profile,harness) ||
    verifyAnnexProperty(row,profile,harness) ||
    verifyAnnexResolution(row,profile,harness) ||
    verifyAnnexRealm(row,profile,harness) ||
    verifyFunctionAccess(row,profile,harness) ||
    verifyFunctionNew(row,profile,harness) ||
    verifyFunctionReturn(row,profile,harness) ||
    verifyFunctionAlias(row,profile,harness) ||
    verifyFunctionResolution(row,profile,harness) ||
    verifyCallArguments(row,profile,harness) ||
    verifyFunctionCompute(row,profile,harness) ||
    verifyCallWith(row,profile,harness) ||
    verifyOrdinaryDynamic(row,profile,harness) ||
    verifyRelationCode(row,profile,harness) ||
    verifyCallParameter(row,profile,harness) ||
    verifyCallbackOrder(row,profile,harness) ||
    verifySineClosure(row,profile,harness) ||
    verifyEvalResult(row,profile,harness) ||
    verifyEvalSyntax(row,profile,harness) ||
    verifyEvalStrictness(row,profile,harness) ||
    verifyEvalScopes(row,profile,harness) ||
    verifyEvalLexical(row,profile,harness) ||
    verifyEvalPreflight(row,profile,harness) ||
    verifyEvalGlobal(row,profile,harness) ||
    verifyEvalCells(row,profile,harness) ||
    verifyEvalVisibility(row,profile,harness) ||
    verifyEvalMeta(row,profile,harness) ||
    verifyEvalOtherRealm(row,profile,harness) ||
    verifyBlockMissing(row,profile,harness) ||
    verifyBranchSyntax(row,profile,harness) ||
    verifyChainEval(row,profile,harness) ||
    verifyArrowEnvironment(row,profile,harness) ||
    verifyTemplateCache(row,profile,harness) ||
    verifyTemplateCacheLoop(row,profile,harness) ||
    verifyTemplateCacheRealm(row,profile,harness) ||
    verifyTemplateFrozen(row,profile,harness) ||
    verifyStatementPairEval(row,profile,harness) ||
    verifyTemplateValues(row,profile,harness) ||
    verifyCallMember(row,profile,harness) ||
    verifyCallInvalid(row,profile,harness) ||
    verifyNewCapture(row,profile,harness) ||
    verifyCallActual(row,profile,harness) ||
    verifyCallOrder(row,profile,harness) ||
    verifyEvalArguments(row,profile,harness) ||
    verifyEvalInherited(row,profile,harness) ||
    verifyEvalForeign(row,profile,harness) ||
    verifyCallCapture(row,profile,harness) ||
    verifyCallBase(row,profile,harness) ||
    verifyReferencePrimitive(row,profile,harness) ||
    verifyReferenceMissing(row,profile,harness) ||
    verifyReferenceDelete(row,profile,harness) ||
    verifyReferenceUpdate(row,profile,harness) ||
    verifyReferenceVoid(row,profile,harness) ||
    verifyReferenceFields(row,profile,harness) ||
    verifyReferenceLineage(row,profile,harness) ||
    verifyReferenceCounter(row,profile,harness) ||
    verifyReferenceAliases(row,profile,harness) ||
    verifyAccessorBuiltin(row,profile,harness) ||
    verifyNumericGlobals(row,profile,harness) ||
    verifyNumericBinding(row,profile,harness) ||
    verifyNumericInput(row,profile,harness) ||
    verifyNumericPrefix(row,profile,harness) ||
    verifyNumericGuards(row,profile,harness) ||
    verifyNumericWrappers(row,profile,harness) ||
    verifyNumericHooks(row,profile,harness) ||
    verifyNumericSpaces(row,profile,harness) ||
    verifyNumericUnits(row,profile,harness) ||
    verifyUriReject(row,profile,harness) ||
    verifyUriHex(row,profile,harness) ||
    verifyUriBinding(row,profile,harness) ||
    verifyUriLiteral(row,profile,harness) ||
    verifyUriSurrogates(row,profile,harness) ||
    verifyUriUnits(row,profile,harness) ||
    verifyUriHooks(row,profile,harness) ||
    verifyUriAscii(row,profile,harness) ||
    verifyUriOctets(row,profile,harness) ||
    verifyScalarArgument(row,profile,harness) ||
    verifyNumberSpelling(row,profile,harness) ||
    verifyNumberHooks(row,profile,harness) ||
    verifyNumberBoxed(row,profile,harness) ||
    verifyMathGather(row,profile,harness) ||
    verifyMathNaN(row,profile,harness) ||
    verifyMathAngle(row,profile,harness) ||
    verifyMathDual(row,profile,harness) ||
    verifyMathRound(row,profile,harness) ||
    verifyMathScalar(row,profile,harness) ||
    verifyMathRandom(row,profile,harness) ||
    verifyMathHalf(row,profile,harness) ||
    verifyWhiteScript(row,profile,harness) ||
    verifyDirectiveEval(row,profile,harness) ||
    verifyCallerPolicy(row,profile,harness) ||
    verifyLineEval(row,profile,harness) ||
    verifyHashbangEval(row,profile,harness) ||
    verifyHashbangFunction(row,profile,harness) ||
    verifyCommentUnits(row,profile,harness) ||
    verifyGlobalLayer(row,profile,harness) ||
    verifyGlobalBridge(row,profile,harness) ||
    verifyGlobalSelected(row,profile,harness) ||
    verifyGlobalHelper(row,profile,harness) ||
    verifySimpleFormalEval(row,profile,harness) ||
    verifyScriptReceiver(row,profile,harness) ||
    verifyOperatorEval(row,profile,harness) ||
    verifyOperatorBoxesDynamic(row,profile,harness) ||
    verifyHarnessGlobal(row,profile,harness) ||
    verifySmCompile(row,profile,harness) ||
    verifySmEvalSyntax(row,profile,harness) ||
    verifySmGenerated(row,profile,harness) ||
    verifySmAwaitParams(row,profile,harness) ||
    verifySmAwaitArrow(row,profile,harness) ||
    verifySmAsyncConstruct(row,profile,harness) ||
    verifySmAsyncEscape(row,profile,harness) ||
    verifySmGeneratorRows(row,profile,harness) ||
    verifySmGeneratorSyntax(row,profile,harness) ||
    verifySmGeneratorRuntime(row,profile,harness) ||
    verifySmStrictSyntax(row,profile,harness) ||
    verifySmStrictControl(row,profile,harness) ||
    verifySmStrictFormals(row,profile,harness) ||
    verifySmStrictLegacy(row,profile,harness) ||
    verifySmStrictPrologue(row,profile,harness) ||
    verifySmStrictStatement(row,profile,harness) ||
    verifySmStrictProperties(row,profile,harness) ||
    verifySmStrictArray(row,profile,harness) ||
    verifySmStrictWrites(row,profile,harness) ||
    verifySmStrictLast(row,profile,harness) ||
    verifySmStrictFrozen(row,profile,harness) ||
    verifySmStrictSlots(row,profile,harness) ||
    verifySmStrictRebind(row,profile,harness) ||
    verifySmStrictEval(row,profile,harness) ||
    verifySmStrictOrigin(row,profile,harness) ||
    verifySmStrictGlobal(row,profile,harness) ||
    verifySmFieldBinding(row,profile,harness) ||
    verifySmClassEnvironments(row,profile,harness) ||
    verifySmTargetCall(row,profile,harness) ||
    verifySmTargetLexical(row,profile,harness) ||
    verifySmTargetDefaults(row,profile,harness) ||
    verifySmSuperAccess(row,profile,harness) ||
    verifySmSuperEval(row,profile,harness) ||
    verifySmClassOverwrite(row,profile,harness) ||
    verifySmClassPrototype(row,profile,harness) ||
    verifyFunctionAnonymousBinding(row,profile,harness) ||
    verifyFunctionEvalWithParam(row,profile,harness) ||
    verifyFunctionParameterCuts(row,profile,harness) ||
    verifyFunctionEvalDeclaration(row,profile,harness) ||
    verifyFunctionNameFor(row,profile,harness) ||
    verifyFunctionNameBinding(row,profile,harness) ||
    verifyFunctionNameAssignment(row,profile,harness) ||
    verifyFunctionNameProperty(row,profile,harness) ||
    verifyFunctionNameMethod(row,profile,harness) ||
    verifyFunctionBuiltinPrototype(row,profile,harness) ||
    verifyFunctionBuiltinConstruct(row,profile,harness) ||
    verifyArgumentIsolation(row,profile,harness) ||
    verifyFunctionRestNames(row,profile,harness) ||
    verifyFunctionEarlyEval(row,profile,harness) ||
    verifyDateOffsetGrid(row,profile,harness) ||
    verifySmClassAccessorSyntax(row,profile,harness) ||
    verifyDateFieldThrow(row,profile,harness) ||
    verifyDatePeerCopy(row,profile,harness) ||
    verifySmMethodYield(row,profile,harness) ||
    verifySmMethodLiteral(row,profile,harness) ||
    verifySmClassHeritage(row,profile,harness) ||
    verifySmClassBound(row,profile,harness) ||
    verifySmClassBuiltins(row,profile,harness) ||
    verifyDateDefaultRows(row,profile,harness) ||
    verifySmClassEval(row,profile,harness) ||
    verifySmSuperSyntax(row,profile,harness) ||
    verifyAsyncLines(row,profile,harness) ||
    verifyGlobalVisibility(row,profile,harness) ||
    verifyGlobalPrimitive(row,profile,harness) ||
    verifyGlobalIdentity(row,profile,harness) ||
    verifyEvalBuiltin(row,profile,harness) ||
    verifyErrorRender(row,profile,harness) ||
    verifyErrorAbrupt(row,profile,harness) ||
    verifyErrorPrototype(row,profile,harness) ||
    verifyErrorIdentity(row,profile,harness) ||
    verifyErrorCause(row,profile,harness) ||
    verifyErrorSequence(row,profile,harness) ||
    verifyAggregateFields(row,profile,harness) ||
    verifyAggregateTarget(row,profile,harness) ||
    verifyAggregateIter(row,profile,harness) ||
    verifyMathSqrt(row,profile,harness) ||
    verifyScalarConstructor(row,profile,harness) ||
    verifyUriWrite(row,profile,harness) ||
    verifyAccessorCatalogue(row,profile,harness) ||
    verifyObjectAttributes(row,profile,harness) ||
    verifyOperatorTypeof(row,profile,harness) ||
    verifyEvalSpacing(row,profile,harness) ||
    verifyStringUnits(row,profile,harness) ||
    verifyStringLegacy(row,profile,harness) ||
    verifyStringLineEval(row,profile,harness) ||
    verifyStringPair(row,profile,harness) ||
    verifyEqualityHook(row,profile,harness) ||
    verifyEqualityIdentity(row,profile,harness) ||
    verifyEqualityThrow(row,profile,harness) ||
    verifyEqualityEval(row,profile,harness) ||
    verifyListActuals(row,profile,harness) ||
    verifyNumberGlobals(row,profile,harness) ||
    verifyGradualUnderflow(row,profile,harness) ||
    verifyAnnexBarrier(row,profile,harness) ||
    verifyAnnexScript(row,profile,harness) ||
    verifyAnnexParameter(row,profile,harness) ||
    verifyAnnexCapture(row,profile,harness) ||
    verifyAnnexGlobal(row,profile,harness) ||
    verifyAnnexLocal(row,profile,harness) ||
    verifyThisForward(row,profile,harness) ||
    verifyThisNest(row,profile,harness) ||
    verifyThisAccessor(row,profile,harness) ||
    verifyThisCreated(row,profile,harness) ||
    verifyThisDynamic(row,profile,harness) ||
    verifyThisReplace(row,profile,harness) ||
    verifyCallActivation(row,profile,harness) ||
    verifyActivationScope(row,profile,harness) ||
    verifyAtomicAccess(row,profile,harness) ||
    verifyAtomicCell(row,profile,harness) ||
    verifyAtomicReject(row,profile,harness) ||
    verifyAtomicWaitGate(row,profile,harness) ||
    verifyBufferMove(row,profile,harness) ||
    verifyBufferSpecies(row,profile,harness) ||
    verifyBufferSlice(row,profile,harness) ||
    verifyBufferView(row,profile,harness) ||
    verifyBufferBuild(row,profile,harness) ||
    verifyBufferTarget(row,profile,harness) ||
    verifyBufferIndex(row,profile,harness) ||
    verifyUint8Hex(row,profile,harness) ||
    verifyUint8Guard(row,profile,harness) ||
    verifyUint8Brand(row,profile,harness) ||
    verifyUint8Encode(row,profile,harness) ||
    verifyUint8Decode(row,profile,harness) ||
    verifyUint8Options(row,profile,harness) ||
    verifyUint8Factory(row,profile,harness) ||
    verifyUint8Limit(row,profile,harness) ||
    verifyBufferMeta(row,profile,harness) ||
    verifyBufferSlots(row,profile,harness) ||
    verifyBufferBoundary(row,profile,harness) ||
    verifyBufferAttempt(row,profile,harness) ||
    verifyAtomicWaitReceiver(row,profile,harness) ||
    verifyAtomicImmediate(row,profile,harness) ||
    verifyAtomicNotify(row,profile,harness) ||
    verifyAtomicViews(row,profile,harness) ||
    verifyAtomicStoreViews(row,profile,harness) ||
    verifyAtomicLockFree(row,profile,harness) ||
    verifyAtomicPause(row,profile,harness) ||
    verifyLexicalEval(row,profile,harness) ||
    (profile === "whileEval" && permitsWhileEval(row)) ||
    (profile === "jumpEval" && permitsJumpEval(row)) ||
    (profile === "switchScopeEval" && permitsSwitchScopeEval(row)) ||
    (profile === "ifChoiceEval" && permitsIfChoiceEval(row)) ||
    (profile === "classicForCellsEval" && permitsClassicForCellsEval(row)) ||
    (profile === "classicForInEval" && permitsClassicForInEval(row)) ||
    (profile === "classicForEval" && permitsClassicForEval(row)) ||
    (profile === "tryCompletion" && permitsTryCompletionEval(row)) ||
    (profile === "tryScopeEval" && permitsTryScopeEval(row)) ||
    (profile === "forInEval" && permitsForInEval(row)) ||
    (profile === "forOfScopeEval" &&
    row.path === "test/language/statements/for-of/scope-head-var-none.js") ||
    (profile === "forInScopeEval" && row.path === "test/language/statements/for-in/scope-head-var-none.js") ||
    (profile === "forOfResize" && verifyResizeHarness(row,harness));
  if (profile === "smTypedForeign" || profile === "argumentIteratorFrames" || profile === "smTypedWrap" || profile === "smTypedAcross" || profile === "smTargetRealm" || profile === "functionClassThrow" || profile === "functionClassThrowRealm" || profile === "functionProxyThrow" || profile === "functionProxyThrowRealm" || profile === "smSuperProxyChain") assert.equal(observe.strings,false,row.path);
  // Each fraction makes more than two million Date writes and offset queries.
  if (profile === "dateOffsetGrid") observe.timeout = 30000;
  // The comment loops each compile a distinct source for every UTF-16 code unit.
  if (profile === "commentUnits" || profile === "commentUnitsHex") observe.timeout = 5000;
  // Each pinned URI script catches 65,514 distinct URIError objects.
  if (profile === "uriWrite" || profile === "uriOctets" || profile === "uriUnitsRaw" || profile === "uriHex" || profile === "uriSurrogates") observe.timeout = 5000;
  return observe;
}
