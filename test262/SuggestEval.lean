import Test262EvalResult
import Test262EvalSyntax
import Test262EvalStrictness
import Test262EvalScopes
import Test262EvalLexical
import Test262EvalPreflight
import Test262EvalGlobal
import Test262EvalCells
import Test262EvalVisibility
import Test262EvalMeta
import Test262EvalOtherRealm
import Test262BlockBindings
import Test262BlockLeave
import Test262BlockMissing
import Test262BlockRedeclare
import Test262BlockKeys
import Test262ValueChoice
import Test262BranchValue
import Test262BranchSyntax
import Test262BranchSyntaxEval
import Test262ChainFlow
import Test262ChainKey
import Test262ChainReceiver
import Test262ChainOperand
import Test262ChainEval
import Test262ChainAwait
import Test262ChainCall
import Test262ChainMember
import Test262ArrowBindings
import Test262ArrowShape
import Test262ArrowCapture
import Test262ArrowSuper
import Test262ArrowEnvironment
import Test262TemplateValues
import Test262TemplateExpressions
import Test262TemplateSteps
import Test262TemplateCache
import Test262TemplateCacheLoop
import Test262TemplateCacheRealm
import Test262TemplateTags
import Test262TemplateFlow
import Test262TemplateFrozen
import Test262StatementPair
import Test262StatementPairEval
import Test262LiteralSpace
import Test262ComputedAsync
import Test262ComputedPower
import Test262AccessorCapture
import Test262ComputedOrder
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def evalResultCandidate (body : String) : Bool :=
  match EvalResult.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalResult.parse ts with
    | some p => EvalResult.both p
    | none => false

private def evalSyntaxCandidate (body : String) : Bool :=
  match EvalSyntax.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalSyntax.parse ts with
    | some p => EvalSyntax.check p
    | none => false

private def evalStrictnessSloppyCandidate (body : String) : Bool :=
  match EvalStrictness.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalStrictness.read .sloppy ts with
    | some p => EvalStrictness.check p
    | none => false


private def evalStrictnessCandidate (body : String) : Bool :=
  match EvalStrictness.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalStrictness.read .both ts with
    | some p => EvalStrictness.check p
    | none => false

private def evalStrictnessStrictCandidate (body : String) : Bool :=
  match EvalStrictness.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalStrictness.read .strict ts with
    | some p => EvalStrictness.check p
    | none => false

private def evalScopesSloppyCandidate (body : String) : Bool :=
  match EvalScopes.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalScopes.read .sloppy ts with
    | some p => EvalScopes.check p
    | none => false


private def evalScopesCandidate (body : String) : Bool :=
  match EvalScopes.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalScopes.read .both ts with
    | some p => EvalScopes.check p
    | none => false

private def evalScopesStrictCandidate (body : String) : Bool :=
  match EvalScopes.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalScopes.read .strict ts with
    | some p => EvalScopes.check p
    | none => false

private def evalLexicalCandidate (body : String) : Bool :=
  match EvalLexical.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalLexical.parse ts with
    | some p => EvalLexical.check p
    | none => false

private def evalPreflightSloppyCandidate (body : String) : Bool :=
  match EvalPreflight.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalPreflight.read .sloppy ts with
    | some p => EvalPreflight.check p
    | none => false


private def evalPreflightCandidate (body : String) : Bool :=
  match EvalPreflight.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalPreflight.read .both ts with
    | some p => EvalPreflight.check p
    | none => false

private def evalPreflightStrictCandidate (body : String) : Bool :=
  match EvalPreflight.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalPreflight.read .strict ts with
    | some p => EvalPreflight.check p
    | none => false

private def evalGlobalSloppyCandidate (body : String) : Bool :=
  match EvalGlobal.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalGlobal.read true .sloppy ts with
    | some p => EvalGlobal.check p
    | none => false


private def evalGlobalCandidate (body : String) : Bool :=
  match EvalGlobal.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalGlobal.read true .both ts with
    | some p => EvalGlobal.check p
    | none => false

private def evalGlobalMultiSloppyCandidate (body : String) : Bool :=
  match EvalGlobal.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalGlobal.read false .sloppy ts with
    | some p => EvalGlobal.check p
    | none => false


private def evalGlobalMultiCandidate (body : String) : Bool :=
  match EvalGlobal.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalGlobal.read false .both ts with
    | some p => EvalGlobal.check p
    | none => false

private def evalCellsSloppyCandidate (body : String) : Bool :=
  match EvalCells.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalCells.parse ts with
    | some p => EvalCells.check p
    | none => false

private def evalVisibilitySloppyCandidate (body : String) : Bool :=
  match EvalVisibility.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalVisibility.read .sloppy ts with
    | some p => EvalVisibility.check p
    | none => false


private def evalVisibilityCandidate (body : String) : Bool :=
  match EvalVisibility.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalVisibility.read .both ts with
    | some p => EvalVisibility.check p
    | none => false

private def evalVisibilityStrictCandidate (body : String) : Bool :=
  match EvalVisibility.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalVisibility.read .strict ts with
    | some p => EvalVisibility.check p
    | none => false

private def evalMetaCandidate (body : String) : Bool :=
  match EvalMeta.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalMeta.parse ts with
    | some p => EvalMeta.check p
    | none => false

private def evalOtherRealmCandidate (body : String) : Bool :=
  match EvalOtherRealm.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalOtherRealm.parse ts with
    | some p => EvalOtherRealm.check p
    | none => false

private def blockBindingsCandidate (body : String) : Bool :=
  match BlockBindings.lex body with
  | .error _ => false
  | .ok ts =>
    match BlockBindings.parse ts with
    | some p => BlockBindings.check p
    | none => false

private def blockLeaveCandidate (body : String) : Bool :=
  match BlockLeave.lex body with
  | .error _ => false
  | .ok ts =>
    match BlockLeave.parse ts with
    | some p => BlockLeave.check p
    | none => false

private def blockMissingCandidate (body : String) : Bool :=
  match BlockMissing.lex body with
  | .error _ => false
  | .ok ts =>
    match BlockMissing.parse ts with
    | some p => BlockMissing.check p
    | none => false

private def blockRedeclareCandidate (body : String) : Bool :=
  match BlockRedeclare.lex body with
  | .error _ => false
  | .ok ts =>
    match BlockRedeclare.parse ts with
    | some (.branch _) => false
    | some p => BlockRedeclare.check p
    | none => false

private def blockKeysCandidate (body : String) : Bool :=
  match BlockKeys.lex body with
  | .error _ => false
  | .ok ts =>
    match BlockKeys.parse ts with
    | some p => BlockKeys.check p
    | none => false

private def valueChoiceCandidate (body : String) : Bool :=
  match ValueChoice.lex body with
  | .error _ => false
  | .ok ts =>
    match ValueChoice.parse ts with
    | some p => ValueChoice.check p
    | none => false

private def branchValueCandidate (body : String) : Bool :=
  match BranchValue.lex body with
  | .error _ => false
  | .ok ts =>
    match BranchValue.parse ts with
    | some p => BranchValue.check p
    | none => false

private def branchSyntaxCandidate (body : String) : Bool :=
  match BranchSyntax.lex body with
  | .error _ => false
  | .ok ts =>
    match BranchSyntax.parse ts with
    | some p => BranchSyntax.check p
    | none => false

private def branchSyntaxEvalCandidate (body : String) : Bool :=
  match BranchSyntaxEval.lex body with
  | .error _ => false
  | .ok ts =>
    match BranchSyntaxEval.parse ts with
    | some p => BranchSyntaxEval.check p
    | none => false

private def chainFlowCandidate (body : String) : Bool :=
  match ChainFlow.lex body with
  | .error _ => false
  | .ok ts =>
    match ChainFlow.parse ts with
    | some p => ChainFlow.check p
    | none => false

private def chainKeyCandidate (body : String) : Bool :=
  match ChainKey.lex body with
  | .error _ => false
  | .ok ts =>
    match ChainKey.parse ts with
    | some p => ChainKey.check p
    | none => false

private def chainReceiverCandidate (body : String) : Bool :=
  match ChainReceiver.lex body with
  | .error _ => false
  | .ok ts =>
    match ChainReceiver.parse ts with
    | some p => ChainReceiver.check p
    | none => false

private def chainOperandCandidate (body : String) : Bool :=
  match ChainOperand.lex body with
  | .error _ => false
  | .ok ts =>
    match ChainOperand.parse ts with
    | some p => ChainOperand.check p
    | none => false

private def chainEvalCandidate (body : String) : Bool :=
  match ChainEval.lex body with
  | .error _ => false
  | .ok ts =>
    match ChainEval.parse ts with
    | some p => ChainEval.check p
    | none => false

private def asyncChainAwaitCandidate (body : String) : Bool :=
  match ChainAwait.lex body with
  | .error _ => false
  | .ok ts =>
    match ChainAwait.parse true ts with
    | some p => ChainAwait.check p
    | none => false

private def asyncChainReturnCandidate (body : String) : Bool :=
  match ChainAwait.lex body with
  | .error _ => false
  | .ok ts =>
    match ChainAwait.parse false ts with
    | some p => ChainAwait.check p
    | none => false

private def chainCallCandidate (body : String) : Bool :=
  match ChainCall.lex body with
  | .error _ => false
  | .ok ts =>
    match ChainCall.parse ts with
    | some p => ChainCall.check p
    | none => false

private def chainMemberCandidate (body : String) : Bool :=
  match ChainMember.lex body with
  | .error _ => false
  | .ok ts =>
    match ChainMember.parse ts with
    | some p => ChainMember.check p
    | none => false

private def arrowBindingsSloppyCandidate (body : String) : Bool :=
  match ArrowBindings.lex body with
  | .error _ => false
  | .ok ts =>
    match ArrowBindings.read .sloppy ts with
    | some p => ArrowBindings.check p
    | none => false


private def arrowBindingsCandidate (body : String) : Bool :=
  match ArrowBindings.lex body with
  | .error _ => false
  | .ok ts =>
    match ArrowBindings.read .both ts with
    | some p => ArrowBindings.check p
    | none => false

private def arrowShapeCandidate (body : String) : Bool :=
  match ArrowShape.lex body with
  | .error _ => false
  | .ok ts =>
    match ArrowShape.parse ts with
    | some p => ArrowShape.check p
    | none => false

private def arrowCaptureSloppyCandidate (body : String) : Bool :=
  match ArrowCapture.lex body with
  | .error _ => false
  | .ok ts =>
    match ArrowCapture.read .sloppy ts with
    | some p => ArrowCapture.check p
    | none => false


private def arrowCaptureCandidate (body : String) : Bool :=
  match ArrowCapture.lex body with
  | .error _ => false
  | .ok ts =>
    match ArrowCapture.read .both ts with
    | some p => ArrowCapture.check p
    | none => false

private def arrowSuperCandidate (body : String) : Bool :=
  match ArrowSuper.lex body with
  | .error _ => false
  | .ok ts =>
    match ArrowSuper.parse ts with
    | some p => ArrowSuper.check p
    | none => false

private def arrowEnvironmentStrictCandidate (body : String) : Bool :=
  match ArrowEnvironment.lex body with
  | .error _ => false
  | .ok ts =>
    match ArrowEnvironment.read .strict ts with
    | some p => ArrowEnvironment.check p
    | none => false

private def arrowEnvironmentSloppyCandidate (body : String) : Bool :=
  match ArrowEnvironment.lex body with
  | .error _ => false
  | .ok ts =>
    match ArrowEnvironment.read .sloppy ts with
    | some p => ArrowEnvironment.check p
    | none => false

private def arrowEnvironmentCandidate (body : String) : Bool :=
  match ArrowEnvironment.lex body with
  | .error _ => false
  | .ok ts =>
    match ArrowEnvironment.read .both ts with
    | some p => ArrowEnvironment.check p
    | none => false

private def templateValuesCandidate (body : String) : Bool :=
  match TemplateValues.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateValues.parse ts with
    | some p => TemplateValues.check p
    | none => false

private def templateExpressionsCandidate (body : String) : Bool :=
  match TemplateExpressions.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateExpressions.parse ts with
    | some p => TemplateExpressions.check p
    | none => false

private def templateStepsCandidate (body : String) : Bool :=
  match TemplateSteps.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateSteps.parse ts with
    | some p => TemplateSteps.check p
    | none => false

private def templateCacheCandidate (body : String) : Bool :=
  match TemplateCache.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateCache.parse false ts with
    | some p => TemplateCache.check p
    | none => false


private def templateCacheCompileCandidate (body : String) : Bool :=
  match TemplateCache.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateCache.parse true ts with
    | some p => TemplateCache.check p
    | none => false

private def templateCacheLoopCandidate (body : String) : Bool :=
  match TemplateCacheLoop.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateCacheLoop.parse false ts with
    | some p => TemplateCacheLoop.check p
    | none => false


private def templateCacheEvalCandidate (body : String) : Bool :=
  match TemplateCacheLoop.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateCacheLoop.parse true ts with
    | some p => TemplateCacheLoop.check p
    | none => false

private def templateCacheRealmCandidate (body : String) : Bool :=
  match TemplateCacheRealm.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateCacheRealm.parse ts with
    | some p => TemplateCacheRealm.check p
    | none => false

private def templateTagsSloppyCandidate (body : String) : Bool :=
  match TemplateTags.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateTags.read .sloppy ts with
    | some p => TemplateTags.check p
    | none => false


private def templateTagsCandidate (body : String) : Bool :=
  match TemplateTags.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateTags.read .both ts with
    | some p => TemplateTags.check p
    | none => false


private def templateTagsStrictCandidate (body : String) : Bool :=
  match TemplateTags.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateTags.read .strict ts with
    | some p => TemplateTags.check p
    | none => false

private def templateFlowCandidate (body : String) : Bool :=
  match TemplateFlow.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateFlow.parse ts with
    | some p => TemplateFlow.check p
    | none => false

private def templateFrozenSloppyCandidate (body : String) : Bool :=
  match TemplateFrozen.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateFrozen.read .sloppy ts with
    | some p => TemplateFrozen.check p
    | none => false


private def templateFrozenCandidate (body : String) : Bool :=
  match TemplateFrozen.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateFrozen.read .both ts with
    | some p => TemplateFrozen.check p
    | none => false


private def templateFrozenStrictCandidate (body : String) : Bool :=
  match TemplateFrozen.lex body with
  | .error _ => false
  | .ok ts =>
    match TemplateFrozen.read .strict ts with
    | some p => TemplateFrozen.check p
    | none => false

private def statementPairCandidate (body : String) : Bool :=
  match StatementPair.lex body with
  | .error _ => false
  | .ok ts =>
    match StatementPair.parse ts with
    | some p => StatementPair.check p
    | none => false

private def statementPairEvalCandidate (body : String) : Bool :=
  match StatementPairEval.lex body with
  | .error _ => false
  | .ok ts =>
    match StatementPairEval.parse ts with
    | some p => StatementPairEval.check p
    | none => false

private def literalSpaceCandidate (body : String) : Bool :=
  match LiteralSpace.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralSpace.parse ts with
    | some p => decide (p.literal = LiteralSpace.sample.literal)
    | none => false

private def computedAsyncCandidate (body : String) : Bool :=
  match ComputedAsync.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedAsync.parse ts with
    | some p => ComputedAsync.check p
    | none => false

private def computedPowerCandidate (body : String) : Bool :=
  match ComputedPower.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedPower.parse ts with
    | some p => ComputedPower.check p
    | none => false

private def accessorCaptureCandidate (body : String) : Bool :=
  match AccessorCapture.lex body with
  | .error _ => false
  | .ok ts =>
    match AccessorCapture.parse ts with
    | some p => AccessorCapture.check p
    | none => false

private def computedOrderCandidate (body : String) : Bool :=
  match ComputedOrder.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedOrder.parse ts with
    | some p => ComputedOrder.check p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["evalResult"] => do
    guard (headerOK header)
    guard (evalResultCandidate body)
    return kind
  | ["evalSyntax"] => do
    guard (headerOK header)
    guard (evalSyntaxCandidate body)
    return kind
  | ["evalStrictnessSloppy"] => do
    guard (headerOK header)
    guard (evalStrictnessSloppyCandidate body)
    return kind
  | ["evalStrictnessStrict"] => do
    guard (headerOK header)
    guard (evalStrictnessStrictCandidate body)
    return kind
  | ["evalStrictness"] => do
    guard (headerOK header)
    guard (evalStrictnessCandidate body)
    return kind
  | ["evalScopes"] => do
    guard (headerOK header)
    guard (evalScopesCandidate body)
    return kind
  | ["evalScopesSloppy"] => do
    guard (headerOK header)
    guard (evalScopesSloppyCandidate body)
    return kind
  | ["evalScopesStrict"] => do
    guard (headerOK header)
    guard (evalScopesStrictCandidate body)
    return kind
  | ["evalLexical"] => do
    guard (headerOK header)
    guard (evalLexicalCandidate body)
    return kind
  | ["evalPreflightSloppy"] => do
    guard (headerOK header)
    guard (evalPreflightSloppyCandidate body)
    return kind
  | ["evalPreflightStrict"] => do
    guard (headerOK header)
    guard (evalPreflightStrictCandidate body)
    return kind
  | ["evalPreflight"] => do
    guard (headerOK header)
    guard (evalPreflightCandidate body)
    return kind
  | ["evalGlobalSloppy"] => do
    guard (headerOK header)
    guard (evalGlobalSloppyCandidate body)
    return kind
  | ["evalGlobal"] => do
    guard (headerOK header)
    guard (evalGlobalCandidate body)
    return kind
  | ["evalGlobalMultiSloppy"] => do
    guard (headerOK header)
    guard (evalGlobalMultiSloppyCandidate body)
    return kind
  | ["evalGlobalMulti"] => do
    guard (headerOK header)
    guard (evalGlobalMultiCandidate body)
    return kind
  | ["evalCellsSloppy"] => do
    guard (headerOK header)
    guard (evalCellsSloppyCandidate body)
    return kind
  | ["evalVisibilitySloppy"] => do
    guard (headerOK header)
    guard (evalVisibilitySloppyCandidate body)
    return kind
  | ["evalVisibilityStrict"] => do
    guard (headerOK header)
    guard (evalVisibilityStrictCandidate body)
    return kind
  | ["evalVisibility"] => do
    guard (headerOK header)
    guard (evalVisibilityCandidate body)
    return kind
  | ["evalMeta"] => do
    guard (headerOK header)
    guard (evalMetaCandidate body)
    return kind
  | ["evalOtherRealm"] => do
    guard (headerOK header)
    guard (evalOtherRealmCandidate body)
    return kind
  | ["blockBindings"] => do
    guard (headerOK header)
    guard (blockBindingsCandidate body)
    return kind
  | ["blockLeave"] => do
    guard (headerOK header)
    guard (blockLeaveCandidate body)
    return kind
  | ["blockMissing"] => do
    guard (headerOK header)
    guard (blockMissingCandidate body)
    return kind
  | ["blockRedeclare"] => do
    guard (headerOK header)
    guard (blockRedeclareCandidate body)
    return kind
  | ["blockKeys"] => do
    guard (headerOK header)
    guard (blockKeysCandidate body)
    return kind
  | ["valueChoice"] => do
    guard (headerOK header)
    guard (valueChoiceCandidate body)
    return kind
  | ["branchValue"] => do
    guard (headerOK header)
    guard (branchValueCandidate body)
    return kind
  | ["branchSyntaxEval"] => do
    guard (headerOK header)
    guard (branchSyntaxEvalCandidate body)
    return kind
  | ["branchSyntax"] => do
    guard (headerOK header)
    guard (branchSyntaxCandidate body)
    return kind
  | ["chainFlow"] => do
    guard (headerOK header)
    guard (chainFlowCandidate body)
    return kind
  | ["chainKey"] => do
    guard (headerOK header)
    guard (chainKeyCandidate body)
    return kind
  | ["chainReceiver"] => do
    guard (headerOK header)
    guard (chainReceiverCandidate body)
    return kind
  | ["chainOperand"] => do
    guard (headerOK header)
    guard (chainOperandCandidate body)
    return kind
  | ["chainEval"] => do
    guard (headerOK header)
    guard (chainEvalCandidate body)
    return kind
  | ["asyncChainAwait"] => do
    guard (headerOK header)
    guard (asyncChainAwaitCandidate body)
    return kind
  | ["asyncChainReturn"] => do
    guard (headerOK header)
    guard (asyncChainReturnCandidate body)
    return kind
  | ["chainCall"] => do
    guard (headerOK header)
    guard (chainCallCandidate body)
    return kind
  | ["chainMember"] => do
    guard (headerOK header)
    guard (chainMemberCandidate body)
    return kind
  | ["arrowBindings"] => do
    guard (headerOK header)
    guard (arrowBindingsCandidate body)
    return kind
  | ["arrowBindingsSloppy"] => do
    guard (headerOK header)
    guard (arrowBindingsSloppyCandidate body)
    return kind
  | ["arrowShape"] => do
    guard (headerOK header)
    guard (arrowShapeCandidate body)
    return kind
  | ["arrowCapture"] => do
    guard (headerOK header)
    guard (arrowCaptureCandidate body)
    return kind
  | ["arrowCaptureSloppy"] => do
    guard (headerOK header)
    guard (arrowCaptureSloppyCandidate body)
    return kind
  | ["arrowSuper"] => do
    guard (headerOK header)
    guard (arrowSuperCandidate body)
    return kind
  | ["arrowEnvironmentSloppy"] => do
    guard (headerOK header)
    guard (arrowEnvironmentSloppyCandidate body)
    return kind
  | ["arrowEnvironment"] => do
    guard (headerOK header)
    guard (arrowEnvironmentCandidate body)
    return kind
  | ["arrowEnvironmentStrict"] => do
    guard (headerOK header)
    guard (arrowEnvironmentStrictCandidate body)
    return kind
  | ["templateValues"] => do
    guard (headerOK header)
    guard (templateValuesCandidate body)
    return kind
  | ["templateExpressions"] => do
    guard (headerOK header)
    guard (templateExpressionsCandidate body)
    return kind
  | ["templateSteps"] => do
    guard (headerOK header)
    guard (templateStepsCandidate body)
    return kind
  | ["templateCache"] => do
    guard (headerOK header)
    guard (templateCacheCandidate body)
    return kind
  | ["templateCacheCompile"] => do
    guard (headerOK header)
    guard (templateCacheCompileCandidate body)
    return kind
  | ["templateCacheLoop"] => do
    guard (headerOK header)
    guard (templateCacheLoopCandidate body)
    return kind
  | ["templateCacheEval"] => do
    guard (headerOK header)
    guard (templateCacheEvalCandidate body)
    return kind
  | ["templateCacheRealm"] => do
    guard (headerOK header)
    guard (templateCacheRealmCandidate body)
    return kind
  | ["templateTags"] => do
    guard (headerOK header)
    guard (templateTagsCandidate body)
    return kind
  | ["templateTagsSloppy"] => do
    guard (headerOK header)
    guard (templateTagsSloppyCandidate body)
    return kind
  | ["templateTagsStrict"] => do
    guard (headerOK header)
    guard (templateTagsStrictCandidate body)
    return kind
  | ["templateFlow"] => do
    guard (headerOK header)
    guard (templateFlowCandidate body)
    return kind
  | ["templateFrozenSloppy"] => do
    guard (headerOK header)
    guard (templateFrozenSloppyCandidate body)
    return kind
  | ["templateFrozenStrict"] => do
    guard (headerOK header)
    guard (templateFrozenStrictCandidate body)
    return kind
  | ["templateFrozen"] => do
    guard (headerOK header)
    guard (templateFrozenCandidate body)
    return kind
  | ["statementPair"] => do
    guard (headerOK header)
    guard (statementPairCandidate body)
    return kind
  | ["statementPairEval"] => do
    guard (headerOK header)
    guard (statementPairEvalCandidate body)
    return kind
  | ["literalSpace"] => do
    guard (headerOK header)
    guard (literalSpaceCandidate body)
    return kind
  | ["computedAsync"] => do
    guard (headerOK header)
    guard (computedAsyncCandidate body)
    return kind
  | ["computedPower"] => do
    guard (headerOK header)
    guard (computedPowerCandidate body)
    return kind
  | ["accessorCapture"] => do
    guard (headerOK header)
    guard (accessorCaptureCandidate body)
    return kind
  | ["computedOrder"] => do
    guard (headerOK header)
    guard (computedOrderCandidate body)
    return kind
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
