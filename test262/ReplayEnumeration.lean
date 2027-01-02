import ReplayBasis
import JModelForInOrderFile
import JModelForInScopeFile
import JModelForInHeadFile
import JModelForInReturnFile
import JModelForInGuardFile
import JModelForInEvalFile
import JModelForInAccumulateFile
import JModelScriptLabelFile
import JModelScriptBreakFile
import Test262ExpressionEval
import Test262StatementTrail
import Test262VariableFrame
import Test262WithTyped
import Test262WithStrict
import Test262WithCapture
import Test262WithEval
import Test262VariableGlobal
import Test262VariableHoist
import Test262LexicalDynamic
import Test262ReturnFlow
import Test262BlockAbrupt
import Test262LexicalCapture
import Test262LexicalShadow
import Test262LexicalUpdate
import Test262LexicalSwitch
import Test262LexicalFor
import Test262LexicalInit
import Test262JumpBlock
import Test262JumpGroup
import Test262JumpLet
import Test262JumpEval
import Test262JumpSum
import Test262JumpLine
import Test262JumpCatch
import Test262LabelBreak
import Test262LabelAwait
import Test262LabelYield
import Test262LetLine
import Test262IfChoice
import Test262IfChoiceEval
import Test262SwitchScope
import Test262SwitchScopeEval
import Test262StaticArrow
import Test262StaticArrowUsing
import Test262TryInteger
import Test262SwitchMatch
import Test262TrySwitch
import Test262TryCompletion
import Test262TryErrors
import Test262TryWith
import Test262TryDelete
import Test262TryReceiver
import Test262ThrowCall
import Test262TryCatch
import Test262TryScope
import Test262TryScopeEval
import Test262TryBindings
import Test262TryForIn
import Test262ThrowArray
import Test262ThrowAlias
import Test262TryFinally
import Test262ThrowValue
import Test262WhileEval
import Test262WhileLabel
import Test262WhileAbrupt
import Test262WhileGuard
import Test262ClassicForLet
import Test262ClassicForContinue
import Test262ClassicForCount
import Test262ClassicForCellsEval
import Test262ClassicForCells
import Test262ClassicForInEval
import Test262ClassicForEmpty
import Test262ClassicForUpdate
import Test262ClassicForDeep
import Test262ClassicForTrap
import Test262ClassicForLabel
import Test262ForInResize
import Test262ClassicFor
import Test262ForInAccumulate
import Test262ForInEval
import Test262ForInGuard
import Test262ForInReturn
import Test262ForInHead
import Test262ForInScope
import Test262ForInOrder
import FlowLexicalInitFile
import FlowLexicalSwitchFile
import FlowLexicalShadowFile
import FlowLexicalCaptureFile
import FlowLexicalDynamicFile
import FlowLexicalForFile
import FlowClassicForFile
import FlowLexicalUpdateFile
import FlowClassicForLabelFile
import FlowClassicForTrapFile
import FlowClassicForDeepFile
import FlowClassicForUpdateFile
import FlowClassicForEmptyFile
import FlowClassicForCellsFile
import FlowClassicForCellsEvalFile
import FlowClassicForInEvalFile
import FlowClassicForCountFile
import FlowClassicForContinueFile
import FlowClassicForLetFile
import FlowIfChoiceFile
import FlowIfChoiceEvalFile
import FlowTryFinallyFile
import FlowTryForInFile
import FlowTryCatchFile
import FlowTryReceiverFile
import FlowTryBindingsFile
import FlowTryScopeFile
import FlowTryScopeEvalFile
import FlowTrySwitchFile
import FlowSwitchMatchFile
import FlowSwitchScopeFile
import FlowSwitchScopeEvalFile
import FlowTryDeleteFile
import FlowTryWithFile
import FlowTryErrorsFile
import FlowTryCompletionFile
import FlowTryIntegerFile
import FlowJumpCatchFile
import FlowJumpLineFile
import FlowJumpSumFile
import FlowJumpEvalFile
import FlowJumpLetFile
import FlowJumpBlockFile
import FlowJumpGroupFile
import FlowBlockAbruptFile
import FlowWithEvalFile
import FlowWithCaptureFile
import FlowVariableHoistFile
import FlowVariableGlobalFile
import FlowVariableFrameFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "forInOrder%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported property order token"
  let some p := ForInOrder.parse ts | throwError "invalid property order test syntax"
  return Lean.toExpr (ts,p)

elab "forInScope%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForInScope.lex body | throwError "unsupported scope token"
  let some p := ForInScope.read .both ts | throwError "invalid lexical iteration test syntax"
  return Lean.toExpr (ts,p)

elab "forInScopeEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForInScope.lex body | throwError "unsupported scope token"
  let some p := ForInScope.read .eval ts | throwError "invalid lexical iteration test syntax"
  return Lean.toExpr (ts,p)

elab "forInHead%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported iteration token"
  let some p := ForInHead.read .both ts | throwError "invalid iteration test syntax"
  return Lean.toExpr (ts,p)

elab "forInHeadSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported iteration token"
  let some p := ForInHead.read .sloppy ts | throwError "invalid iteration test syntax"
  return Lean.toExpr (ts,p)

elab "forInReturn%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported return in enumeration token"
  let some p := ForInReturn.parse ts | throwError "invalid return in enumeration test syntax"
  return Lean.toExpr (ts,p)

elab "forInGuard%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForInGuard.lex body | throwError "unsupported guarded enumeration token"
  let some p := ForInGuard.parse ts | throwError "invalid guarded enumeration test syntax"
  return Lean.toExpr (ts,p)

elab "forInEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForInEval.lex body | throwError "unsupported nested enumeration token"
  let some p := ForInEval.parse ts | throwError "invalid nested enumeration test syntax"
  return Lean.toExpr (ts,p)

elab "forInAccumulate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForInAccumulate.lex body | throwError "unsupported string accumulation token"
  let some p := ForInAccumulate.parse ts | throwError "invalid string accumulation test syntax"
  return Lean.toExpr (ts,p)

elab "classicFor%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported classic loop token"
  let some p := ClassicFor.parse ts | throwError "invalid classic loop test syntax"
  return Lean.toExpr (ts,p)

elab "forInResize%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported diagnostic fixed view token"
  let some p := ForInResize.parse ts | throwError "invalid diagnostic fixed view test syntax"
  return Lean.toExpr (ts,p)

elab "classicForLabel%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForLabel.lex body | throwError "unsupported nested labelled loop token"
  let some p := ClassicForLabel.parse ts | throwError "invalid nested labelled loop test syntax"
  return Lean.toExpr (ts,p)

elab "classicForTrap%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForLabel.lex body | throwError "unsupported abrupt classic loop token"
  let some p := ClassicForTrap.parse ts | throwError "invalid abrupt classic loop test syntax"
  return Lean.toExpr (ts,p)

elab "classicForDeep%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForLabel.lex body | throwError "unsupported iteration token"
  let some p := ClassicForDeep.read .both ts | throwError "invalid iteration test syntax"
  return Lean.toExpr (ts,p)

elab "classicForDeepSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForLabel.lex body | throwError "unsupported iteration token"
  let some p := ClassicForDeep.read .sloppy ts | throwError "invalid iteration test syntax"
  return Lean.toExpr (ts,p)

elab "classicForUpdate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForUpdate.lex body | throwError "unsupported arithmetic loop token"
  let some p := ClassicForUpdate.parse ts | throwError "invalid arithmetic loop test syntax"
  return Lean.toExpr (ts,p)

elab "classicForEmpty%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForEmpty.lex body | throwError "unsupported counter token"
  let some p := ClassicForEmpty.read .direct ts | throwError "invalid counter or nested Script"
  return Lean.toExpr (ts,p)

elab "classicForEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForEmpty.lex body | throwError "unsupported counter token"
  let some p := ClassicForEmpty.read .nested ts | throwError "invalid counter or nested Script"
  return Lean.toExpr (ts,p)

elab "classicForInEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForInEval.lex body | throwError "unsupported nested membership token"
  let some p := ClassicForInEval.parse ts | throwError "invalid nested membership test syntax"
  return Lean.toExpr (ts,p)

elab "classicForCells%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForCells.lex body | throwError "unsupported captured loop binding token"
  let some p := ClassicForCells.parse ts | throwError "invalid captured loop binding test syntax"
  return Lean.toExpr (ts,p)

elab "classicForCellsEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForCellsEval.lex body | throwError "unsupported loop eval closure token"
  let some p := ClassicForCellsEval.parse ts | throwError "invalid loop eval closure test syntax"
  return Lean.toExpr (ts,p)

elab "classicForCount%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForCount.lex body | throwError "unsupported lexical count token"
  let some p := ClassicForCount.parse ts | throwError "invalid lexical count test syntax"
  return Lean.toExpr (ts,p)

elab "classicForContinue%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForContinue.lex body | throwError "unsupported continue sequence token"
  let some p := ClassicForContinue.parse ts | throwError "invalid continue sequence test syntax"
  return Lean.toExpr (ts,p)

elab "classicForLet%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassicForLet.lex body | throwError "unsupported bare let expression token"
  let some p := ClassicForLet.parse ts | throwError "invalid bare let expression test syntax"
  return Lean.toExpr (ts,p)

elab "whileGuard%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WhileGuard.lex body | throwError "unsupported while guard token"
  let some p := WhileGuard.parse ts | throwError "invalid while guard test syntax"
  return Lean.toExpr (ts,p)

elab "whileAbrupt%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WhileAbrupt.lex body | throwError "unsupported while abrupt token"
  let some p := WhileAbrupt.parse ts | throwError "invalid while abrupt test syntax"
  return Lean.toExpr (ts,p)

elab "whileLabel%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WhileLabel.lex body | throwError "unsupported while label token"
  let some p := WhileLabel.parse ts | throwError "invalid while label test syntax"
  return Lean.toExpr (ts,p)

elab "whileEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WhileEval.lex body | throwError "unsupported while eval token"
  let some p := WhileEval.parse ts | throwError "invalid while eval test syntax"
  return Lean.toExpr (ts,p)

elab "throwValue%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ThrowValue.lex body | throwError "unsupported throw operand token"
  let some p := ThrowValue.parse ts | throwError "invalid throw operand test syntax"
  return Lean.toExpr (ts,p)

elab "tryFinally%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryFinally.lex body | throwError "unsupported function cleanup token"
  let some p := TryFinally.parse ts | throwError "invalid function cleanup test syntax"
  return Lean.toExpr (ts,p)

elab "throwAlias%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ThrowAlias.lex body | throwError "unsupported caught object token"
  let some p := ThrowAlias.parse ts | throwError "invalid caught object test syntax"
  return Lean.toExpr (ts,p)

elab "throwArray%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ThrowArray.lex body | throwError "unsupported caught arrays token"
  let some p := ThrowArray.parse ts | throwError "invalid caught arrays test syntax"
  return Lean.toExpr (ts,p)

elab "tryForIn%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryForIn.lex body | throwError "unsupported protected for-in token"
  let some p := TryForIn.parse ts | throwError "invalid protected for-in test syntax"
  return Lean.toExpr (ts,p)

elab "tryBindings%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryBindings.lex body | throwError "unsupported catch and function bindings token"
  let some p := TryBindings.parse ts | throwError "invalid catch and function bindings test syntax"
  return Lean.toExpr (ts,p)

elab "tryScope%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryScope.lex body | throwError "unsupported catch environment token"
  let some p := TryScope.parse ts | throwError "invalid catch environment test syntax"
  return Lean.toExpr (ts,p)


elab "tryScopeEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryScopeEval.lex body | throwError "unsupported non-strict catch evaluation token"
  let some p := TryScopeEval.parse ts | throwError "invalid non-strict catch evaluation test syntax"
  return Lean.toExpr (ts,p)

elab "tryCatch%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryCatch.lex body | throwError "unsupported variable and lexical catches token"
  let some p := TryCatch.parse ts | throwError "invalid variable and lexical catches test syntax"
  return Lean.toExpr (ts,p)

elab "throwCall%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ThrowCall.lex body | throwError "unsupported call as throw operand token"
  let some p := ThrowCall.parse ts | throwError "invalid call as throw operand test syntax"
  return Lean.toExpr (ts,p)

elab "tryReceiver%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryReceiver.lex body | throwError "unsupported catch identifier receiver token"
  let some p := TryReceiver.parse ts | throwError "invalid catch identifier receiver test syntax"
  return Lean.toExpr (ts,p)

elab "tryDelete%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryDelete.lex body | throwError "unsupported non-strict catch deletion token"
  let some p := TryDelete.parse ts | throwError "invalid non-strict catch deletion test syntax"
  return Lean.toExpr (ts,p)

elab "tryWith%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryWith.lex body | throwError "unsupported with environment transfer token"
  let some p := TryWith.parse ts | throwError "invalid with environment transfer test syntax"
  return Lean.toExpr (ts,p)

elab "tryErrors%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryErrors.lex body | throwError "unsupported error construction under catch token"
  let some p := TryErrors.parse ts | throwError "invalid error construction under catch test syntax"
  return Lean.toExpr (ts,p)

elab "tryCompletion%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryCompletion.lex body | throwError "unsupported direct eval and finally token"
  let some p := TryCompletion.parse ts | throwError "invalid direct eval and finally test syntax"
  return Lean.toExpr (ts,p)

elab "trySwitch%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TrySwitch.lex body | throwError "unsupported try switch token"
  let some p := TrySwitch.parse ts | throwError "invalid try switch test syntax"
  return Lean.toExpr (ts,p)

elab "switchMatch%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SwitchMatch.lex body | throwError "unsupported switch selector token"
  let some p := SwitchMatch.parse ts | throwError "invalid switch selector test syntax"
  return Lean.toExpr (ts,p)

elab "tryInteger%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryInteger.lex body | throwError "unsupported numeric constructor token"
  let some p := TryInteger.parse ts | throwError "invalid numeric constructor test syntax"
  return Lean.toExpr (ts,p)

elab "staticArrow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StaticArrow.lex body | throwError "unsupported static arrow token"
  let some p := StaticArrow.parse ts | throwError "invalid static arrow test syntax"
  return Lean.toExpr (ts,p)

elab "staticArrowUsing%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StaticArrowUsing.lex body | throwError "unsupported resource arrow token"
  let some p := StaticArrowUsing.parse ts | throwError "invalid resource arrow test syntax"
  return Lean.toExpr (ts,p)

elab "switchScope%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SwitchScope.lex body | throwError "unsupported switch lexical scope token"
  let some p := SwitchScope.parse ts | throwError "invalid switch lexical scope test syntax"
  return Lean.toExpr (ts,p)

elab "switchScopeEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SwitchScopeEval.lex body | throwError "unsupported switch var eval token"
  let some p := SwitchScopeEval.parse ts | throwError "invalid switch var eval test syntax"
  return Lean.toExpr (ts,p)

elab "ifChoice%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IfChoice.lex body | throwError "unsupported conditional statement token"
  let some p := IfChoice.parse ts | throwError "invalid conditional statement test syntax"
  return Lean.toExpr (ts,p)

elab "ifChoiceEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IfChoiceEval.lex body | throwError "unsupported Boolean eval token"
  let some p := IfChoiceEval.parse ts | throwError "invalid Boolean eval test syntax"
  return Lean.toExpr (ts,p)

elab "letLine%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LetLine.lex body | throwError "unsupported non-strict let ASI token"
  let some p := LetLine.parse ts | throwError "invalid non-strict let ASI test syntax"
  return Lean.toExpr (ts,p)

elab "labelAwait%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LabelAwait.lex body | throwError "unsupported top-level await label token"
  let some p := LabelAwait.parse ts | throwError "invalid top-level await label test syntax"
  return Lean.toExpr (ts,p)

elab "labelYield%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LabelYield.lex body | throwError "unsupported sloppy yield label token"
  let some p := LabelYield.parse ts | throwError "invalid sloppy yield label test syntax"
  return Lean.toExpr (ts,p)

elab "labelBreak%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LabelBreak.lex body | throwError "unsupported labelled break token"
  let some p := LabelBreak.parse ts | throwError "invalid labelled break test syntax"
  return Lean.toExpr (ts,p)

elab "jumpCatch%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := JumpCatch.lex body | throwError "unsupported jump in catch token"
  let some p := JumpCatch.parse ts | throwError "invalid jump in catch test syntax"
  return Lean.toExpr (ts,p)

elab "jumpLine%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := JumpLine.lex body | throwError "unsupported line-sensitive transfer token"
  let some p := JumpLine.parse ts | throwError "invalid line-sensitive transfer test syntax"
  return Lean.toExpr (ts,p)

elab "jumpSum%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := JumpSum.lex body | throwError "unsupported sum before transfer token"
  let some p := JumpSum.parse ts | throwError "invalid sum before transfer test syntax"
  return Lean.toExpr (ts,p)

elab "jumpEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := JumpEval.lex body | throwError "unsupported invalid eval jump token"
  let some p := JumpEval.parse ts | throwError "invalid invalid eval jump test syntax"
  return Lean.toExpr (ts,p)

elab "jumpLet%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := JumpLet.lex body | throwError "unsupported lexical continue token"
  let some p := JumpLet.parse ts | throwError "invalid lexical continue test syntax"
  return Lean.toExpr (ts,p)

elab "jumpGroup%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := JumpGroup.lex body | throwError "unsupported multi-label jumps token"
  let some p := JumpGroup.parse ts | throwError "invalid multi-label jumps test syntax"
  return Lean.toExpr (ts,p)

elab "jumpBlock%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := JumpBlock.lex body | throwError "unsupported block transfer token"
  let some p := JumpBlock.parse ts | throwError "invalid block transfer test syntax"
  return Lean.toExpr (ts,p)

elab "lexicalInit%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LexicalInit.lex body | throwError "unsupported pre-initialization access token"
  let some p := LexicalInit.parse ts | throwError "invalid pre-initialization access test syntax"
  return Lean.toExpr (ts,p)

elab "lexicalFor%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LexicalFor.lex body | throwError "unsupported lexical for loop capture token"
  let some p := LexicalFor.parse ts | throwError "invalid lexical for loop capture test syntax"
  return Lean.toExpr (ts,p)

elab "lexicalSwitch%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LexicalSwitch.lex body | throwError "unsupported single lexical switch token"
  let some p := LexicalSwitch.parse ts | throwError "invalid single lexical switch test syntax"
  return Lean.toExpr (ts,p)

elab "lexicalUpdate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LexicalUpdate.lex body | throwError "unsupported const loop assignment token"
  let some p := LexicalUpdate.parse ts | throwError "invalid const loop assignment test syntax"
  return Lean.toExpr (ts,p)

elab "lexicalShadow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LexicalShadow.lex body | throwError "unsupported nested lexical bindings token"
  let some p := LexicalShadow.parse ts | throwError "invalid nested lexical bindings test syntax"
  return Lean.toExpr (ts,p)

elab "lexicalCapture%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LexicalCapture.lex body | throwError "unsupported lexical closure token"
  let some p := LexicalCapture.parse ts | throwError "invalid lexical closure test syntax"
  return Lean.toExpr (ts,p)

elab "blockAbrupt%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BlockAbrupt.lex body | throwError "unsupported abrupt block token"
  let some p := BlockAbrupt.parse ts | throwError "invalid abrupt block test syntax"
  return Lean.toExpr (ts,p)

elab "returnFlow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ReturnFlow.lex body | throwError "unsupported function return token"
  let some p := ReturnFlow.parse ts | throwError "invalid function return test syntax"
  return Lean.toExpr (ts,p)

elab "lexicalDynamic%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported restricted-binding token"
  let some p := LexicalDynamic.read .both ts | throwError "invalid restricted-binding test syntax"
  return Lean.toExpr (ts,p)

elab "lexicalDynamicStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported restricted-binding token"
  let some p := LexicalDynamic.read .strict ts | throwError "invalid restricted-binding test syntax"
  return Lean.toExpr (ts,p)

elab "lexicalDirectSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported restricted-binding token"
  let some p := LexicalDynamic.read .direct ts | throwError "invalid restricted-binding test syntax"
  return Lean.toExpr (ts,p)

elab "lexicalNamesSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported restricted-binding token"
  let some p := LexicalDynamic.read .names ts | throwError "invalid restricted-binding test syntax"
  return Lean.toExpr (ts,p)

elab "variableHoist%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported declaration token"
  let some p := VariableHoist.read .both ts | throwError "invalid declaration test syntax"
  return Lean.toExpr (ts,p)

elab "variableHoistEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported declaration token"
  let some p := VariableHoist.read .sloppy ts | throwError "invalid declaration test syntax"
  return Lean.toExpr (ts,p)

elab "variableGlobal%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := VariableGlobal.lex body | throwError "unsupported global declaration token"
  let some p := VariableGlobal.read .both ts | throwError "invalid global declaration test syntax"
  return Lean.toExpr (ts,p)

elab "variableGlobalSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := VariableGlobal.lex body | throwError "unsupported global declaration token"
  let some p := VariableGlobal.read .sloppy ts | throwError "invalid global declaration test syntax"
  return Lean.toExpr (ts,p)

elab "withEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WithEval.lex body | throwError "unsupported with environment transfer token"
  let some p := WithEval.parse ts | throwError "invalid with environment transfer test syntax"
  return Lean.toExpr (ts,p)

elab "withCapture%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WithCapture.lex body | throwError "unsupported object environment token"
  let some p := WithCapture.read .script ts | throwError "invalid object environment test syntax"
  return Lean.toExpr (ts,p)

elab "withCaptureEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WithCapture.lex body | throwError "unsupported object environment token"
  let some p := WithCapture.read .eval ts | throwError "invalid object environment test syntax"
  return Lean.toExpr (ts,p)

elab "withStatement%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported strictness token"
  let some p := WithStrict.read .statement ts | throwError "invalid strictness test syntax"
  return Lean.toExpr (ts,p)


elab "withConstructorRejected%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported strictness token"
  let some p := WithStrict.read .rejected ts | throwError "invalid strictness test syntax"
  return Lean.toExpr (ts,p)

elab "withConstructorStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported strictness token"
  let some p := WithStrict.read .strict ts | throwError "invalid strictness test syntax"
  return Lean.toExpr (ts,p)

elab "withTyped%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WithTyped.lex body | throwError "unsupported with environment transfer token"
  let some p := WithTyped.parse ts | throwError "invalid with environment transfer test syntax"
  return Lean.toExpr (ts,p)

elab "variableFrame%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := VariableFrame.lex body | throwError "unsupported var declaration order token"
  let some p := VariableFrame.parse ts | throwError "invalid var declaration order test syntax"
  return Lean.toExpr (ts,p)

elab "statementTrail%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StatementTrail.lex body | throwError "unsupported statement completion token"
  let some p := StatementTrail.read .both ts | throwError "invalid statement completion test syntax"
  return Lean.toExpr (ts,p)

elab "statementTrailSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StatementTrail.lex body | throwError "unsupported statement completion token"
  let some p := StatementTrail.read .sloppy ts | throwError "invalid statement completion test syntax"
  return Lean.toExpr (ts,p)

elab "expressionEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ExpressionEval.lex body | throwError "unsupported direct expression token"
  let some p := ExpressionEval.parse ts | throwError "invalid direct expression test syntax"
  return Lean.toExpr (ts,p)
