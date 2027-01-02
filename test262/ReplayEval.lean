import ReplayBasis
import JModelAsyncChain
import Test262ArrowEnvironment
import Test262ArrowSuper
import Test262PromiseSpecSource
import Test262ArrowCapture
import Test262ArrowShape
import Test262ArrowBindings
import Test262ChainMember
import Test262ChainCall
import Test262ChainAwaitRules
import Test262ChainRejection
import Test262ChainEval
import Test262ChainOperand
import Test262ChainReceiver
import Test262ChainKey
import Test262ChainFlow
import Test262BranchSyntax
import Test262BranchSyntaxEval
import Test262BranchValue
import Test262ValueChoice
import Test262BlockSwitchResult
import Test262BlockKeys
import Test262BlockRedeclare
import Test262BlockMissing
import Test262BlockLeave
import Test262BlockBindings
import Test262EvalOtherRealm
import Test262EvalMeta
import Test262EvalVisibility
import Test262EvalCells
import Test262EvalGlobal
import Test262EvalPreflight
import Test262EvalLexical
import Test262EvalScopes
import Test262EvalStrictness
import Test262EvalSyntax
import Test262EvalResult
import FlowOptionalFile
import FlowEvalResultFile
import FlowEvalSyntaxFile
import FlowEvalStrictnessFile
import FlowEvalScopesFile
import FlowEvalPreflightFile
import FlowEvalGlobalFile
import FlowEvalCellsFile
import FlowEvalVisibilityFile
import FlowEvalMetaFile
import FlowEvalLexicalFile
import FlowBlockBindingsFile
import FlowBlockLeaveFile
import FlowBlockMissingFile
import FlowBlockRedeclareFile
import FlowBlockSwitchResultFile
import FlowBlockKeysFile
import FlowEvalOtherRealmFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "evalResult%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalResult.lex body | throwError "unsupported EvalResult token"
  let some p := EvalResult.parse ts | throwError "invalid EvalResult test syntax"
  return Lean.toExpr (ts,p)

elab "evalSyntax%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalSyntax.lex body | throwError "unsupported EvalSyntax token"
  let some p := EvalSyntax.parse ts | throwError "invalid EvalSyntax test syntax"
  return Lean.toExpr (ts,p)

elab "evalStrictnessSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalStrictness.lex body | throwError "unsupported eval strictness token"
  let some p := EvalStrictness.read .sloppy ts | throwError "invalid eval strictness test syntax"
  return Lean.toExpr (ts,p)


elab "evalStrictness%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalStrictness.lex body | throwError "unsupported eval strictness token"
  let some p := EvalStrictness.read .both ts | throwError "invalid eval strictness test syntax"
  return Lean.toExpr (ts,p)

elab "evalStrictnessStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalStrictness.lex body | throwError "unsupported eval strictness token"
  let some p := EvalStrictness.read .strict ts | throwError "invalid eval strictness test syntax"
  return Lean.toExpr (ts,p)

elab "evalScopesSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalScopes.lex body | throwError "unsupported eval environment token"
  let some p := EvalScopes.read .sloppy ts | throwError "invalid eval environment test syntax"
  return Lean.toExpr (ts,p)


elab "evalScopes%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalScopes.lex body | throwError "unsupported eval environment token"
  let some p := EvalScopes.read .both ts | throwError "invalid eval environment test syntax"
  return Lean.toExpr (ts,p)

elab "evalScopesStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalScopes.lex body | throwError "unsupported eval environment token"
  let some p := EvalScopes.read .strict ts | throwError "invalid eval environment test syntax"
  return Lean.toExpr (ts,p)

elab "evalLexical%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalLexical.lex body | throwError "unsupported EvalLexical token"
  let some p := EvalLexical.parse ts | throwError "invalid EvalLexical test syntax"
  return Lean.toExpr (ts,p)

elab "evalPreflightSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalPreflight.lex body | throwError "unsupported eval declaration preflight token"
  let some p := EvalPreflight.read .sloppy ts | throwError "invalid eval declaration preflight test syntax"
  return Lean.toExpr (ts,p)


elab "evalPreflight%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalPreflight.lex body | throwError "unsupported eval declaration preflight token"
  let some p := EvalPreflight.read .both ts | throwError "invalid eval declaration preflight test syntax"
  return Lean.toExpr (ts,p)

elab "evalPreflightStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalPreflight.lex body | throwError "unsupported eval declaration preflight token"
  let some p := EvalPreflight.read .strict ts | throwError "invalid eval declaration preflight test syntax"
  return Lean.toExpr (ts,p)

elab "evalGlobalSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalGlobal.lex body | throwError "unsupported global eval initialization token"
  let some p := EvalGlobal.read true .sloppy ts | throwError "invalid global eval initialization test syntax"
  return Lean.toExpr (ts,p)


elab "evalGlobal%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalGlobal.lex body | throwError "unsupported global eval initialization token"
  let some p := EvalGlobal.read true .both ts | throwError "invalid global eval initialization test syntax"
  return Lean.toExpr (ts,p)

elab "evalGlobalMultiSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalGlobal.lex body | throwError "unsupported global eval initialization token"
  let some p := EvalGlobal.read false .sloppy ts | throwError "invalid global eval initialization test syntax"
  return Lean.toExpr (ts,p)


elab "evalGlobalMulti%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalGlobal.lex body | throwError "unsupported global eval initialization token"
  let some p := EvalGlobal.read false .both ts | throwError "invalid global eval initialization test syntax"
  return Lean.toExpr (ts,p)

elab "evalCellsSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalCells.lex body | throwError "unsupported eval cell lifetime token"
  let some p := EvalCells.parse ts | throwError "invalid eval cell lifetime test syntax"
  return Lean.toExpr (ts,p)

elab "evalVisibilitySloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalVisibility.lex body | throwError "unsupported eval environment visibility token"
  let some p := EvalVisibility.read .sloppy ts | throwError "invalid eval environment visibility test syntax"
  return Lean.toExpr (ts,p)


elab "evalVisibility%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalVisibility.lex body | throwError "unsupported eval environment visibility token"
  let some p := EvalVisibility.read .both ts | throwError "invalid eval environment visibility test syntax"
  return Lean.toExpr (ts,p)

elab "evalVisibilityStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalVisibility.lex body | throwError "unsupported eval environment visibility token"
  let some p := EvalVisibility.read .strict ts | throwError "invalid eval environment visibility test syntax"
  return Lean.toExpr (ts,p)

elab "evalMeta%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalMeta.lex body | throwError "unsupported EvalMeta token"
  let some p := EvalMeta.parse ts | throwError "invalid EvalMeta test syntax"
  return Lean.toExpr (ts,p)

elab "evalOtherRealm%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalOtherRealm.lex body | throwError "unsupported EvalOtherRealm token"
  let some p := EvalOtherRealm.parse ts | throwError "invalid EvalOtherRealm test syntax"
  return Lean.toExpr (ts,p)

elab "blockBindings%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BlockBindings.lex body | throwError "unsupported BlockBindings token"
  let some p := BlockBindings.parse ts | throwError "invalid BlockBindings test syntax"
  return Lean.toExpr (ts,p)

elab "blockLeave%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BlockLeave.lex body | throwError "unsupported BlockLeave token"
  let some p := BlockLeave.parse ts | throwError "invalid BlockLeave test syntax"
  return Lean.toExpr (ts,p)

elab "blockMissing%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BlockMissing.lex body | throwError "unsupported BlockMissing token"
  let some p := BlockMissing.parse ts | throwError "invalid BlockMissing test syntax"
  return Lean.toExpr (ts,p)

elab "blockRedeclare%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BlockRedeclare.lex body | throwError "unsupported BlockRedeclare token"
  let some p := BlockRedeclare.parse ts | throwError "invalid BlockRedeclare test syntax"
  return Lean.toExpr (ts,p)

elab "blockKeys%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BlockKeys.lex body | throwError "unsupported BlockKeys token"
  let some p := BlockKeys.parse ts | throwError "invalid BlockKeys test syntax"
  return Lean.toExpr (ts,p)

elab "blockSwitchResult%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BlockRedeclare.lex body | throwError "unsupported switch token"
  let some fallback := BlockSwitchResult.parse ts | throwError "invalid switch diagnostic syntax"
  return Lean.toExpr (ts,fallback)

elab "valueChoice%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ValueChoice.lex body | throwError "unsupported ValueChoice token"
  let some p := ValueChoice.parse ts | throwError "invalid ValueChoice test syntax"
  return Lean.toExpr (ts,p)

elab "branchValue%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BranchValue.lex body | throwError "unsupported BranchValue token"
  let some p := BranchValue.parse ts | throwError "invalid BranchValue test syntax"
  return Lean.toExpr (ts,p)

elab "branchSyntax%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BranchSyntax.lex body | throwError "unsupported BranchSyntax token"
  let some p := BranchSyntax.parse ts | throwError "invalid BranchSyntax test syntax"
  return Lean.toExpr (ts,p)

elab "branchSyntaxEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BranchSyntaxEval.lex body | throwError "unsupported BranchSyntaxEval token"
  let some p := BranchSyntaxEval.parse ts | throwError "invalid BranchSyntaxEval test syntax"
  return Lean.toExpr (ts,p)

elab "chainFlow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ChainFlow.lex body | throwError "unsupported ChainFlow token"
  let some p := ChainFlow.parse ts | throwError "invalid ChainFlow test syntax"
  return Lean.toExpr (ts,p)

elab "chainKey%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ChainKey.lex body | throwError "unsupported ChainKey token"
  let some p := ChainKey.parse ts | throwError "invalid ChainKey test syntax"
  return Lean.toExpr (ts,p)

elab "chainReceiver%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ChainReceiver.lex body | throwError "unsupported ChainReceiver token"
  let some p := ChainReceiver.parse ts | throwError "invalid ChainReceiver test syntax"
  return Lean.toExpr (ts,p)

elab "chainOperand%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ChainOperand.lex body | throwError "unsupported ChainOperand token"
  let some p := ChainOperand.parse ts | throwError "invalid ChainOperand test syntax"
  return Lean.toExpr (ts,p)

elab "chainEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ChainEval.lex body | throwError "unsupported ChainEval token"
  let some p := ChainEval.parse ts | throwError "invalid ChainEval test syntax"
  return Lean.toExpr (ts,p)

elab "asyncChainRejected%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ChainRejection.lex body | throwError "unsupported async diagnostic token"
  let some p := ChainRejection.parse ts | throwError "invalid async diagnostic syntax"
  return Lean.toExpr (ts,p)

elab "asyncChainAwait%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ChainAwait.lex body | throwError "unsupported ChainAwait token"
  let some p := ChainAwait.parse true ts | throwError "invalid ChainAwait test syntax"
  return Lean.toExpr (ts,p)

elab "asyncChainReturn%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ChainAwait.lex body | throwError "unsupported ChainAwait token"
  let some p := ChainAwait.parse false ts | throwError "invalid ChainAwait test syntax"
  return Lean.toExpr (ts,p)

elab "chainCall%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ChainCall.lex body | throwError "unsupported ChainCall token"
  let some p := ChainCall.parse ts | throwError "invalid ChainCall test syntax"
  return Lean.toExpr (ts,p)

elab "chainMember%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ChainMember.lex body | throwError "unsupported ChainMember token"
  let some p := ChainMember.parse ts | throwError "invalid ChainMember test syntax"
  return Lean.toExpr (ts,p)

elab "arrowBindingsSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrowBindings.lex body | throwError "unsupported ArrowBindings Script token"
  let some p := ArrowBindings.read .sloppy ts | throwError "invalid ArrowBindings Script test syntax"
  return Lean.toExpr (ts,p)


elab "arrowBindings%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrowBindings.lex body | throwError "unsupported ArrowBindings Script token"
  let some p := ArrowBindings.read .both ts | throwError "invalid ArrowBindings Script test syntax"
  return Lean.toExpr (ts,p)

elab "arrowShape%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrowShape.lex body | throwError "unsupported ArrowShape token"
  let some p := ArrowShape.parse ts | throwError "invalid ArrowShape test syntax"
  return Lean.toExpr (ts,p)

elab "arrowCaptureSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrowCapture.lex body | throwError "unsupported ArrowCapture Script token"
  let some p := ArrowCapture.read .sloppy ts | throwError "invalid ArrowCapture Script test syntax"
  return Lean.toExpr (ts,p)


elab "arrowCapture%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrowCapture.lex body | throwError "unsupported ArrowCapture Script token"
  let some p := ArrowCapture.read .both ts | throwError "invalid ArrowCapture Script test syntax"
  return Lean.toExpr (ts,p)

elab "arrowSuper%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrowSuper.lex body | throwError "unsupported ArrowSuper token"
  let some p := ArrowSuper.parse ts | throwError "invalid ArrowSuper test syntax"
  return Lean.toExpr (ts,p)

elab "arrowEnvironmentStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrowEnvironment.lex body | throwError "unsupported ArrowEnvironment Script token"
  let some p := ArrowEnvironment.read .strict ts | throwError "invalid ArrowEnvironment Script test syntax"
  return Lean.toExpr (ts,p)

elab "arrowEnvironmentSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrowEnvironment.lex body | throwError "unsupported ArrowEnvironment Script token"
  let some p := ArrowEnvironment.read .sloppy ts | throwError "invalid ArrowEnvironment Script test syntax"
  return Lean.toExpr (ts,p)

elab "arrowEnvironment%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrowEnvironment.lex body | throwError "unsupported ArrowEnvironment Script token"
  let some p := ArrowEnvironment.read .both ts | throwError "invalid ArrowEnvironment Script test syntax"
  return Lean.toExpr (ts,p)
