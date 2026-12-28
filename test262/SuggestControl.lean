import Test262OptionalLoop
import Test262ForInOrder
import Test262ForInScope
import Test262ForInHead
import Test262ForInReturn
import Test262ForInGuard
import Test262ForInEval
import Test262ForInAccumulate
import Test262ClassicFor
import Test262ClassicForLabel
import Test262ClassicForTrap
import Test262ClassicForDeep
import Test262ClassicForUpdate
import Test262ClassicForEmpty
import Test262ClassicForInEval
import Test262ClassicForCells
import Test262ClassicForCellsEval
import Test262ClassicForCount
import Test262ClassicForContinue
import Test262ClassicForLet
import Test262WhileGuard
import Test262WhileAbrupt
import Test262WhileLabel
import Test262WhileEval
import Test262ThrowValue
import Test262TryLoop
import Test262TryFinally
import Test262ThrowAlias
import Test262ThrowArray
import Test262TryForIn
import Test262TryFunction
import Test262TryBindings
import Test262TryScope
import Test262TryScopeEval
import Test262TryCatch
import Test262ThrowCall
import Test262TryReceiver
import Test262TryDelete
import Test262TryWith
import Test262TryErrors
import Test262TryCompletion
import Test262TrySwitch
import Test262SwitchMatch
import Test262TryInteger
import Test262StaticArrow
import Test262StaticArrowUsing
import Test262SwitchScope
import Test262SwitchScopeEval
import Test262IfChoice
import Test262IfChoiceEval
import Test262LetLine
import Test262LabelAwait
import Test262LabelYield
import Test262LabelBreak
import Test262JumpCatch
import Test262JumpLine
import Test262JumpSum
import Test262JumpEval
import Test262JumpLet
import Test262JumpGroup
import Test262JumpBlock
import Test262LexicalInit
import Test262LexicalFor
import Test262LexicalSwitch
import Test262LexicalUpdate
import Test262LexicalShadow
import Test262LexicalCapture
import Test262BlockAbrupt
import Test262ReturnFlow
import Test262LexicalDynamic
import Test262VariableHoist
import Test262VariableGlobal
import Test262WithEval
import Test262WithCapture
import Test262WithStrict
import Test262WithTyped
import Test262VariableFrame
import Test262StatementTrail
import Test262ExpressionEval
import Test262AnnexCatch
import Test262AnnexForIn
import Test262AnnexLabel
import Test262AnnexEval
import Test262AnnexConflict
import Lean.Data.Json

/- Closed discovery routes that do not fall back to the general selector.
The JavaScript driver partitions input and restores original source order.
No candidate decision is accepted as evidence by the kernel replay. -/
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["optionalLoop"] => do
    guard (headerOK header)
    let .ok ts := Optional.lex body | none
    let p ← OptionalLoop.parse ts
    guard (OptionalLoop.check p)
    return kind
  | ["forInScope"] => do
    guard (headerOK header)
    let .ok ts := ForInScope.lex body | none
    let p ← ForInScope.read .both ts
    guard (ForInScope.check p)
    return kind
  | ["forInScopeEval"] => do
    guard (headerOK header)
    let .ok ts := ForInScope.lex body | none
    let p ← ForInScope.read .eval ts
    guard (ForInScope.check p)
    return kind
  | ["forInHead"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← ForInHead.read .both ts
    guard (ForInHead.check p)
    return kind
  | ["forInHeadSloppy"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← ForInHead.read .sloppy ts
    guard (ForInHead.check p)
    return kind
  | ["classicForDeep"] => do
    guard (headerOK header)
    let .ok ts := ClassicForLabel.lex body | none
    let p ← ClassicForDeep.read .both ts
    guard (ClassicForDeep.check p)
    return kind
  | ["classicForDeepSloppy"] => do
    guard (headerOK header)
    let .ok ts := ClassicForLabel.lex body | none
    let p ← ClassicForDeep.read .sloppy ts
    guard (ClassicForDeep.check p)
    return kind
  | ["classicForEmpty"] => do
    guard (headerOK header)
    let .ok ts := ClassicForEmpty.lex body | none
    let p ← ClassicForEmpty.read .direct ts
    guard (ClassicForEmpty.check p)
    return kind
  | ["classicForEval"] => do
    guard (headerOK header)
    let .ok ts := ClassicForEmpty.lex body | none
    let p ← ClassicForEmpty.read .nested ts
    guard (ClassicForEmpty.check p)
    return kind
  | ["forInOrder"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← ForInOrder.parse ts
    guard (ForInOrder.check p)
    return kind
  | ["forInReturn"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← ForInReturn.parse ts
    guard (ForInReturn.check p)
    return kind
  | ["forInGuard"] => do
    guard (headerOK header)
    let .ok ts := ForInGuard.lex body | none
    let p ← ForInGuard.parse ts
    guard (ForInGuard.check p)
    return kind
  | ["forInEval"] => do
    guard (headerOK header)
    let .ok ts := ForInEval.lex body | none
    let p ← ForInEval.parse ts
    guard (ForInEval.check p)
    return kind
  | ["forInAccumulate"] => do
    guard (headerOK header)
    let .ok ts := ForInAccumulate.lex body | none
    let p ← ForInAccumulate.parse ts
    guard (ForInAccumulate.check p)
    return kind
  | ["classicFor"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← ClassicFor.parse ts
    guard (ClassicFor.check p)
    return kind
  | ["classicForLabel"] => do
    guard (headerOK header)
    let .ok ts := ClassicForLabel.lex body | none
    let p ← ClassicForLabel.parse ts
    guard (ClassicForLabel.check p)
    return kind
  | ["classicForTrap"] => do
    guard (headerOK header)
    let .ok ts := ClassicForLabel.lex body | none
    let p ← ClassicForTrap.parse ts
    guard (ClassicForTrap.check p)
    return kind
  | ["classicForUpdate"] => do
    guard (headerOK header)
    let .ok ts := ClassicForUpdate.lex body | none
    let p ← ClassicForUpdate.parse ts
    guard (ClassicForUpdate.check p)
    return kind
  | ["classicForInEval"] => do
    guard (headerOK header)
    let .ok ts := ClassicForInEval.lex body | none
    let p ← ClassicForInEval.parse ts
    guard (ClassicForInEval.check p)
    return kind
  | ["classicForCells"] => do
    guard (headerOK header)
    let .ok ts := ClassicForCells.lex body | none
    let p ← ClassicForCells.parse ts
    guard (ClassicForCells.check p)
    return kind
  | ["classicForCellsEval"] => do
    guard (headerOK header)
    let .ok ts := ClassicForCellsEval.lex body | none
    let p ← ClassicForCellsEval.parse ts
    guard (ClassicForCellsEval.check p)
    return kind
  | ["classicForCount"] => do
    guard (headerOK header)
    let .ok ts := ClassicForCount.lex body | none
    let p ← ClassicForCount.parse ts
    guard (ClassicForCount.check p)
    return kind
  | ["classicForContinue"] => do
    guard (headerOK header)
    let .ok ts := ClassicForContinue.lex body | none
    let p ← ClassicForContinue.parse ts
    guard (ClassicForContinue.check p)
    return kind
  | ["classicForLet"] => do
    guard (headerOK header)
    let .ok ts := ClassicForLet.lex body | none
    let p ← ClassicForLet.parse ts
    guard (ClassicForLet.check p)
    return kind
  | ["whileGuard"] => do
    guard (headerOK header)
    let .ok ts := WhileGuard.lex body | none
    let p ← WhileGuard.parse ts
    guard (WhileGuard.check p)
    return kind
  | ["whileAbrupt"] => do
    guard (headerOK header)
    let .ok ts := WhileAbrupt.lex body | none
    let p ← WhileAbrupt.parse ts
    guard (WhileAbrupt.check p)
    return kind
  | ["whileLabel"] => do
    guard (headerOK header)
    let .ok ts := WhileLabel.lex body | none
    let p ← WhileLabel.parse ts
    guard (WhileLabel.check p)
    return kind
  | ["whileEval"] => do
    guard (headerOK header)
    let .ok ts := WhileEval.lex body | none
    let p ← WhileEval.parse ts
    guard (WhileEval.check p)
    return kind
  | ["throwValue"] => do
    guard (headerOK header)
    let .ok ts := ThrowValue.lex body | none
    let p ← ThrowValue.parse ts
    guard (ThrowValue.check p)
    return kind
  | ["tryLoop"] => do
    guard (headerOK header)
    let .ok ts := TryLoop.lex body | none
    let p ← TryLoop.parse ts
    guard (TryLoop.check p)
    return kind
  | ["tryFinally"] => do
    guard (headerOK header)
    let .ok ts := TryFinally.lex body | none
    let p ← TryFinally.parse ts
    guard (TryFinally.check p)
    return kind
  | ["throwAlias"] => do
    guard (headerOK header)
    let .ok ts := ThrowAlias.lex body | none
    let p ← ThrowAlias.parse ts
    guard (ThrowAlias.check p)
    return kind
  | ["throwArray"] => do
    guard (headerOK header)
    let .ok ts := ThrowArray.lex body | none
    let p ← ThrowArray.parse ts
    guard (ThrowArray.check p)
    return kind
  | ["tryForIn"] => do
    guard (headerOK header)
    let .ok ts := TryForIn.lex body | none
    let p ← TryForIn.parse ts
    guard (TryForIn.check p)
    return kind
  | ["tryFunction"] => do
    guard (headerOK header)
    let .ok ts := TryFunction.lex body | none
    let p ← TryFunction.parse ts
    guard (TryFunction.check p)
    return kind
  | ["tryBindings"] => do
    guard (headerOK header)
    let .ok ts := TryBindings.lex body | none
    let p ← TryBindings.parse ts
    guard (TryBindings.check p)
    return kind
  | ["tryScope"] => do
    guard (headerOK header)
    let .ok ts := TryScope.lex body | none
    let p ← TryScope.parse ts
    guard (TryScope.check p)
    return kind
  | ["tryScopeEval"] => do
    guard (headerOK header)
    let .ok ts := TryScopeEval.lex body | none
    let p ← TryScopeEval.parse ts
    guard (TryScopeEval.check p)
    return kind
  | ["tryCatch"] => do
    guard (headerOK header)
    let .ok ts := TryCatch.lex body | none
    let p ← TryCatch.parse ts
    guard (TryCatch.check p)
    return kind
  | ["throwCall"] => do
    guard (headerOK header)
    let .ok ts := ThrowCall.lex body | none
    let p ← ThrowCall.parse ts
    guard (ThrowCall.check p)
    return kind
  | ["tryReceiver"] => do
    guard (headerOK header)
    let .ok ts := TryReceiver.lex body | none
    let p ← TryReceiver.parse ts
    guard (TryReceiver.check p)
    return kind
  | ["tryDelete"] => do
    guard (headerOK header)
    let .ok ts := TryDelete.lex body | none
    let p ← TryDelete.parse ts
    guard (TryDelete.check p)
    return kind
  | ["tryWith"] => do
    guard (headerOK header)
    let .ok ts := TryWith.lex body | none
    let p ← TryWith.parse ts
    guard (TryWith.check p)
    return kind
  | ["tryErrors"] => do
    guard (headerOK header)
    let .ok ts := TryErrors.lex body | none
    let p ← TryErrors.parse ts
    guard (TryErrors.check p)
    return kind
  | ["tryCompletion"] => do
    guard (headerOK header)
    let .ok ts := TryCompletion.lex body | none
    let p ← TryCompletion.parse ts
    guard (TryCompletion.check p)
    return kind
  | ["trySwitch"] => do
    guard (headerOK header)
    let .ok ts := TrySwitch.lex body | none
    let p ← TrySwitch.parse ts
    guard (TrySwitch.check p)
    return kind
  | ["switchMatch"] => do
    guard (headerOK header)
    let .ok ts := SwitchMatch.lex body | none
    let p ← SwitchMatch.parse ts
    guard (SwitchMatch.check p)
    return kind
  | ["tryInteger"] => do
    guard (headerOK header)
    let .ok ts := TryInteger.lex body | none
    let p ← TryInteger.parse ts
    guard (TryInteger.check p)
    return kind
  | ["staticArrow"] => do
    guard (headerOK header)
    let .ok ts := StaticArrow.lex body | none
    let p ← StaticArrow.parse ts
    guard (StaticArrow.check p)
    return kind
  | ["staticArrowUsing"] => do
    guard (headerOK header)
    let .ok ts := StaticArrowUsing.lex body | none
    let p ← StaticArrowUsing.parse ts
    guard (StaticArrowUsing.check p)
    return kind
  | ["switchScope"] => do
    guard (headerOK header)
    let .ok ts := SwitchScope.lex body | none
    let p ← SwitchScope.parse ts
    guard (SwitchScope.check p)
    return kind
  | ["switchScopeEval"] => do
    guard (headerOK header)
    let .ok ts := SwitchScopeEval.lex body | none
    let p ← SwitchScopeEval.parse ts
    guard (SwitchScopeEval.check p)
    return kind
  | ["ifChoice"] => do
    guard (headerOK header)
    let .ok ts := IfChoice.lex body | none
    let p ← IfChoice.parse ts
    guard (IfChoice.check p)
    return kind
  | ["ifChoiceEval"] => do
    guard (headerOK header)
    let .ok ts := IfChoiceEval.lex body | none
    let p ← IfChoiceEval.parse ts
    guard (IfChoiceEval.check p)
    return kind
  | ["letLine"] => do
    guard (headerOK header)
    let .ok ts := LetLine.lex body | none
    let p ← LetLine.parse ts
    guard (LetLine.check p)
    return kind
  | ["labelAwait"] => do
    guard (headerOK header)
    let .ok ts := LabelAwait.lex body | none
    let p ← LabelAwait.parse ts
    guard (LabelAwait.check p)
    return kind
  | ["labelYield"] => do
    guard (headerOK header)
    let .ok ts := LabelYield.lex body | none
    let p ← LabelYield.parse ts
    guard (LabelYield.check p)
    return kind
  | ["labelBreak"] => do
    guard (headerOK header)
    let .ok ts := LabelBreak.lex body | none
    let p ← LabelBreak.parse ts
    guard (LabelBreak.check p)
    return kind
  | ["jumpCatch"] => do
    guard (headerOK header)
    let .ok ts := JumpCatch.lex body | none
    let p ← JumpCatch.parse ts
    guard (JumpCatch.check p)
    return kind
  | ["jumpLine"] => do
    guard (headerOK header)
    let .ok ts := JumpLine.lex body | none
    let p ← JumpLine.parse ts
    guard (JumpLine.check p)
    return kind
  | ["jumpSum"] => do
    guard (headerOK header)
    let .ok ts := JumpSum.lex body | none
    let p ← JumpSum.parse ts
    guard (JumpSum.check p)
    return kind
  | ["jumpLet"] => do
    guard (headerOK header)
    let .ok ts := JumpLet.lex body | none
    let p ← JumpLet.parse ts
    guard (JumpLet.check p)
    return kind
  | ["jumpGroup"] => do
    guard (headerOK header)
    let .ok ts := JumpGroup.lex body | none
    let p ← JumpGroup.parse ts
    guard (JumpGroup.check p)
    return kind
  | ["jumpBlock"] => do
    guard (headerOK header)
    let .ok ts := JumpBlock.lex body | none
    let p ← JumpBlock.parse ts
    guard (JumpBlock.check p)
    return kind
  | ["lexicalInit"] => do
    guard (headerOK header)
    let .ok ts := LexicalInit.lex body | none
    let p ← LexicalInit.parse ts
    guard (LexicalInit.check p)
    return kind
  | ["lexicalFor"] => do
    guard (headerOK header)
    let .ok ts := LexicalFor.lex body | none
    let p ← LexicalFor.parse ts
    guard (LexicalFor.check p)
    return kind
  | ["lexicalSwitch"] => do
    guard (headerOK header)
    let .ok ts := LexicalSwitch.lex body | none
    let p ← LexicalSwitch.parse ts
    guard (LexicalSwitch.check p)
    return kind
  | ["lexicalUpdate"] => do
    guard (headerOK header)
    let .ok ts := LexicalUpdate.lex body | none
    let p ← LexicalUpdate.parse ts
    guard (LexicalUpdate.check p)
    return kind
  | ["lexicalShadow"] => do
    guard (headerOK header)
    let .ok ts := LexicalShadow.lex body | none
    let p ← LexicalShadow.parse ts
    guard (LexicalShadow.check p)
    return kind
  | ["lexicalCapture"] => do
    guard (headerOK header)
    let .ok ts := LexicalCapture.lex body | none
    let p ← LexicalCapture.parse ts
    guard (LexicalCapture.check p)
    return kind
  | ["blockAbrupt"] => do
    guard (headerOK header)
    let .ok ts := BlockAbrupt.lex body | none
    let p ← BlockAbrupt.parse ts
    guard (BlockAbrupt.check p)
    return kind
  | ["returnFlow"] => do
    guard (headerOK header)
    let .ok ts := ReturnFlow.lex body | none
    let p ← ReturnFlow.parse ts
    guard (ReturnFlow.check p)
    return kind
  | ["lexicalDynamic"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← LexicalDynamic.read .both ts
    guard (LexicalDynamic.check p)
    return kind
  | ["lexicalDynamicStrict"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← LexicalDynamic.read .strict ts
    guard (LexicalDynamic.check p)
    return kind
  | ["lexicalDirectSloppy"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← LexicalDynamic.read .direct ts
    guard (LexicalDynamic.check p)
    return kind
  | ["lexicalNamesSloppy"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← LexicalDynamic.read .names ts
    guard (LexicalDynamic.check p)
    return kind
  | ["variableHoist"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← VariableHoist.read .both ts
    guard (VariableHoist.check p)
    return kind
  | ["variableHoistEval"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← VariableHoist.read .sloppy ts
    guard (VariableHoist.check p)
    return kind
  | ["variableGlobal"] => do
    guard (headerOK header)
    let .ok ts := VariableGlobal.lex body | none
    let p ← VariableGlobal.read .both ts
    guard (VariableGlobal.check p)
    return kind
  | ["variableGlobalSloppy"] => do
    guard (headerOK header)
    let .ok ts := VariableGlobal.lex body | none
    let p ← VariableGlobal.read .sloppy ts
    guard (VariableGlobal.check p)
    return kind
  | ["withEval"] => do
    guard (headerOK header)
    let .ok ts := WithEval.lex body | none
    let p ← WithEval.parse ts
    guard (WithEval.check p)
    return kind
  | ["withCapture"] => do
    guard (headerOK header)
    let .ok ts := WithCapture.lex body | none
    let p ← WithCapture.read .script ts
    guard (WithCapture.check p)
    return kind
  | ["withCaptureEval"] => do
    guard (headerOK header)
    let .ok ts := WithCapture.lex body | none
    let p ← WithCapture.read .eval ts
    guard (WithCapture.check p)
    return kind
  | ["withStatement"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← WithStrict.read .statement ts
    guard (WithStrict.check p)
    return kind
  | ["withConstructorRejected"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← WithStrict.read .rejected ts
    guard (WithStrict.check p)
    return kind
  | ["withConstructorStrict"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← WithStrict.read .strict ts
    guard (WithStrict.check p)
    return kind
  | ["withTyped"] => do
    guard (headerOK header)
    let .ok ts := WithTyped.lex body | none
    let p ← WithTyped.parse ts
    guard (WithTyped.check p)
    return kind
  | ["variableFrame"] => do
    guard (headerOK header)
    let .ok ts := VariableFrame.lex body | none
    let p ← VariableFrame.parse ts
    guard (VariableFrame.check p)
    return kind
  | ["statementTrail"] => do
    guard (headerOK header)
    let .ok ts := StatementTrail.lex body | none
    let p ← StatementTrail.read .both ts
    guard (StatementTrail.check p)
    return kind
  | ["statementTrailSloppy"] => do
    guard (headerOK header)
    let .ok ts := StatementTrail.lex body | none
    let p ← StatementTrail.read .sloppy ts
    guard (StatementTrail.check p)
    return kind
  | ["expressionEval"] => do
    guard (headerOK header)
    let .ok ts := ExpressionEval.lex body | none
    let p ← ExpressionEval.parse ts
    guard (ExpressionEval.check p)
    return kind
  | ["annexCatch"] => do
    guard (headerOK header)
    let .ok ts := AnnexCatch.lex body | none
    let p ← AnnexCatch.parse ts
    guard (AnnexCatch.check p)
    return kind
  | ["annexForIn"] => do
    guard (headerOK header)
    let .ok ts := AnnexForIn.lex body | none
    let p ← AnnexForIn.parse ts
    guard (AnnexForIn.check p)
    return kind
  | ["annexLabel"] => do
    guard (headerOK header)
    let .ok ts := AnnexLabel.lex body | none
    let p ← AnnexLabel.parse ts
    guard (AnnexLabel.check p)
    return kind
  | ["annexEval"] => do
    guard (headerOK header)
    let .ok ts := AnnexEval.lex body | none
    let p ← AnnexEval.parse ts
    guard (AnnexEval.check p)
    return kind
  | ["annexConflict"] => do
    guard (headerOK header)
    let .ok ts := AnnexConflict.lex body | none
    let p ← AnnexConflict.parse ts
    guard (AnnexConflict.check p)
    return kind
  | ["jumpEval"] => do
    guard (headerOK header)
    let .ok ts := JumpEval.lex body | none
    let p ← JumpEval.parse ts
    guard (JumpEval.check p)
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
