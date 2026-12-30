import Test262WhiteScript
import Test262Directive
import Test262DirectiveWrite
import Test262DirectiveEval
import Test262LanguageWords
import Test262WordTable
import Test262IdentifierProps
import Test262LineBreaks
import Test262CommentBinding
import Test262LineEval
import Test262HashbangScript
import Test262HashbangEval
import Test262HashbangFunction
import Test262CommentUnits
import Test262GlobalTop
import Test262GlobalLayer
import Test262GlobalBridge
import Test262GlobalSelected
import Test262GlobalHelper
import Test262IdentifierWalk
import Test262IdentifierRead
import Test262CallTarget
import Test262TargetLines
import Test262TargetSuper
import Test262AsyncTargetUnary
import Test262RestArguments
import Test262RestCapture
import Test262RestSubclass
import Test262FormalPatterns
import Test262AwaitName
import Test262AwaitReaction
import Test262AwaitOrder
import Test262DerivedThis
import Test262DerivedReturn
import Test262AsyncClassSuper
import Test262ClassInnerName
import Test262ClassEntry
import Test262CallerPolicy
import Test262ClassPoison
import Test262ClassLabels
import Test262ClassCaptureArgs
import Test262ClassForwardArgs
import Test262SimpleFormal
import Test262SimpleFormalEval
import Test262ImmediateCalls
import Test262ScriptReceiver
import Test262AnnexEscape
import Test262AnnexEscapeScalar
import Test262AnnexEscapeSurface
import Test262AnnexEscapeHooks
import Test262TailPosition
import Test262AsyncSum
import Test262ErmClosed
import Test262ErmOrder
import Test262ErmState
import Test262ErmFailure
import Test262ErmAbrupt
import Test262ErmSuppressed
import Test262ErmFlow
import Test262ErmLoop
import Test262ErmYield
import Test262ErmDiscard
import Test262AsyncSelfDone
import Test262AsyncSelfThrow
import Test262AsyncSelfWait
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["whiteScript"] => do
    guard (headerOK header)
    let .ok ts := WhiteScript.lex body | none
    let p ← WhiteScript.parse ts
    guard (WhiteScript.approved false p)
    return kind
  | ["whiteScriptEval"] => do
    guard (headerOK header)
    let .ok ts := WhiteScript.lex body | none
    let p ← WhiteScript.parse ts
    guard (WhiteScript.approved true p)
    return kind
  | ["directive"] => do
    guard (headerOK header)
    let .ok ts := Directive.lex body | none
    let p ← Directive.parse ts
    guard (Directive.approved p)
    return kind
  | ["directiveWrite"] => do
    guard (headerOK header)
    let .ok ts := DirectiveWrite.lex body | none
    let p ← DirectiveWrite.parse ts
    guard (DirectiveWrite.approved p)
    return kind
  | ["directiveEval"] => do
    guard (headerOK header)
    let .ok ts := DirectiveEval.lex body | none
    let p ← DirectiveEval.parse ts
    guard (DirectiveEval.approved p)
    return kind
  | ["languageWords"] => do
    guard (headerOK header)
    let .ok ts := LanguageWords.lex body | none
    let p ← LanguageWords.parse ts
    guard (LanguageWords.approved false p)
    return kind
  | ["languageWordsSloppy"] => do
    guard (headerOK header)
    let .ok ts := LanguageWords.lex body | none
    let p ← LanguageWords.parse ts
    guard (LanguageWords.approved true p)
    return kind
  | ["wordTable"] => do
    guard (headerOK header)
    let .ok ts := WordTable.lex body | none
    let p ← WordTable.parse ts
    guard (WordTable.approved p)
    return kind
  | ["identifierProps"] => do
    guard (headerOK header)
    let .ok ts := IdentifierProps.lex body | none
    let p ← IdentifierProps.parse ts
    guard (IdentifierProps.approved p)
    return kind
  | ["lineBreaks"] => do
    guard (headerOK header)
    let .ok ts := LineBreaks.lex body | none
    let p ← LineBreaks.parse ts
    guard (LineBreaks.approved p)
    return kind
  | ["commentBinding"] => do
    guard (headerOK header)
    let .ok ts := CommentBinding.lex body | none
    let p ← CommentBinding.parse ts
    guard (CommentBinding.approved p)
    return kind
  | ["lineEval"] => do
    guard (headerOK header)
    let .ok ts := LineEval.lex body | none
    let p ← LineEval.parse ts
    guard (LineEval.approved p)
    return kind
  | ["hashbangScript"] => do
    guard (header == "")
    let .ok ts := HashbangScript.lex body | none
    let p ← HashbangScript.parse ts
    guard (HashbangScript.approved p)
    return kind
  | ["hashbangEval"] => do
    guard (headerOK header)
    let .ok ts := HashbangEval.lex body | none
    let p ← HashbangEval.parse ts
    guard (HashbangEval.approved p)
    return kind
  | ["hashbangFunction"] => do
    guard (headerOK header)
    let .ok ts := HashbangFunction.lex body | none
    let p ← HashbangFunction.parse ts
    guard (HashbangFunction.approved p)
    return kind
  | ["commentUnits"] => do
    guard (headerOK header)
    let .ok ts := CommentUnits.lex body | none
    let p ← CommentUnits.parse ts
    guard (CommentUnits.approved p)
    return kind
  | ["commentUnitsHex"] => do
    guard (headerOK header)
    let .ok ts := CommentUnits.lex body | none
    let p ← CommentUnits.parse ts
    guard (CommentUnits.approved p)
    return kind
  | ["globalTop"] => do
    guard (headerOK header)
    let .ok ts := GlobalTop.lex body | none
    let p ← GlobalTop.parse ts
    guard (GlobalTop.approved none p)
    return kind
  | ["globalTopSloppy"] => do
    guard (headerOK header)
    let .ok ts := GlobalTop.lex body | none
    let p ← GlobalTop.parse ts
    guard (GlobalTop.approved (some false) p)
    return kind
  | ["globalTopStrict"] => do
    guard (headerOK header)
    let .ok ts := GlobalTop.lex body | none
    let p ← GlobalTop.parse ts
    guard (GlobalTop.approved (some true) p)
    return kind
  | ["globalLayer"] => do
    guard (headerOK header)
    let .ok ts := GlobalLayer.lex body | none
    let p ← GlobalLayer.parse ts
    guard (GlobalLayer.approved none p)
    return kind
  | ["globalLayerSloppy"] => do
    guard (headerOK header)
    let .ok ts := GlobalLayer.lex body | none
    let p ← GlobalLayer.parse ts
    guard (GlobalLayer.approved (some false) p)
    return kind
  | ["globalBridge"] => do
    guard (headerOK header)
    let .ok ts := GlobalBridge.lex body | none
    let p ← GlobalBridge.parse ts
    guard (GlobalBridge.approved p)
    return kind
  | ["globalSelected"] => do
    guard (headerOK header)
    let .ok ts := GlobalSelected.lex body | none
    let p ← GlobalSelected.parse ts
    guard (GlobalSelected.approved false p)
    return kind
  | ["globalSelectedEval"] => do
    guard (headerOK header)
    let .ok ts := GlobalSelected.lex body | none
    let p ← GlobalSelected.parse ts
    guard (GlobalSelected.approved true p)
    return kind
  | ["globalHelper"] => do
    guard (headerOK header)
    let .ok ts := GlobalHelper.lex body | none
    let p ← GlobalHelper.parse ts
    guard (GlobalHelper.approved p)
    return kind
  | ["identifierWalk"] => do
    guard (headerOK header)
    let .ok ts := IdentifierWalk.lex body | none
    let p ← IdentifierWalk.parse ts
    guard (IdentifierWalk.approved none p)
    return kind
  | ["identifierWalkSloppy"] => do
    guard (headerOK header)
    let .ok ts := IdentifierWalk.lex body | none
    let p ← IdentifierWalk.parse ts
    guard (IdentifierWalk.approved (some false) p)
    return kind
  | ["identifierRead"] => do
    guard (headerOK header)
    let .ok ts := IdentifierRead.lex body | none
    let p ← IdentifierRead.parse ts
    guard (IdentifierRead.approved p)
    return kind
  | ["callTarget"] => do
    guard (headerOK header)
    let .ok ts := CallTarget.lex body | none
    let p ← CallTarget.parse ts
    guard (CallTarget.approved p)
    return kind
  | ["targetLines"] => do
    guard (headerOK header)
    let .ok ts := TargetLines.lex body | none
    let p ← TargetLines.parse ts
    guard (TargetLines.approved p)
    return kind
  | ["targetSuper"] => do
    guard (headerOK header)
    let .ok ts := TargetSuper.lex body | none
    let p ← TargetSuper.parse ts
    guard (TargetSuper.approved p)
    return kind
  | ["asyncTargetUnary"] => do
    guard (headerOK header)
    let .ok ts := AsyncTargetUnary.lex body | none
    let p ← AsyncTargetUnary.parse ts
    guard (AsyncTargetUnary.approved p)
    return kind
  | ["restArguments"] => do
    guard (headerOK header)
    let .ok ts := RestArguments.lex body | none
    let p ← RestArguments.parse ts
    guard (RestArguments.approved p)
    return kind
  | ["restCapture"] => do
    guard (headerOK header)
    let .ok ts := RestCapture.lex body | none
    let p ← RestCapture.parse ts
    guard (RestCapture.approved p)
    return kind
  | ["restSubclass"] => do
    guard (headerOK header)
    let .ok ts := RestSubclass.lex body | none
    let p ← RestSubclass.parse ts
    guard (RestSubclass.approved p)
    return kind
  | ["formalPatterns"] => do
    guard (headerOK header)
    let .ok ts := FormalPatterns.lex body | none
    let p ← FormalPatterns.parse ts
    guard (FormalPatterns.approved p)
    return kind
  | ["awaitName"] => do
    guard (headerOK header)
    let .ok ts := AwaitName.lex body | none
    let p ← AwaitName.parse ts
    guard (AwaitName.approved p)
    return kind
  | ["asyncAwaitReaction"] => do
    guard (headerOK header)
    let .ok ts := AwaitReaction.lex body | none
    let p ← AwaitReaction.parse ts
    guard (AwaitReaction.approved p)
    return kind
  | ["asyncAwaitOrder"] => do
    guard (headerOK header)
    let .ok ts := AwaitOrder.lex body | none
    let p ← AwaitOrder.parse ts
    guard (AwaitOrder.approved p)
    return kind
  | ["derivedThis"] => do
    guard (headerOK header)
    let .ok ts := DerivedThis.lex body | none
    let p ← DerivedThis.parse ts
    guard (DerivedThis.approved p)
    return kind
  | ["derivedReturn"] => do
    guard (headerOK header)
    let .ok ts := DerivedReturn.lex body | none
    let p ← DerivedReturn.parse ts
    guard (DerivedReturn.approved p)
    return kind
  | ["asyncClassSuper"] => do
    guard (headerOK header)
    let .ok ts := AsyncClassSuper.lex body | none
    let p ← AsyncClassSuper.parse ts
    guard (AsyncClassSuper.approved true p)
    return kind
  | ["classPromise"] => do
    guard (headerOK header)
    let .ok ts := AsyncClassSuper.lex body | none
    let p ← AsyncClassSuper.parse ts
    guard (AsyncClassSuper.approved false p)
    return kind
  | ["classInnerName"] => do
    guard (headerOK header)
    let .ok ts := ClassInnerName.lex body | none
    let p ← ClassInnerName.parse ts
    guard (ClassInnerName.approved p)
    return kind
  | ["classEntry"] => do
    guard (headerOK header)
    let .ok ts := ClassEntry.lex body | none
    let p ← ClassEntry.parse ts
    guard (ClassEntry.approved p)
    return kind
  | ["callerPolicyStrict"] => do
    guard (headerOK header)
    let .ok ts := CallerPolicy.lex body | none
    let p ← CallerPolicy.parse ts
    guard (CallerPolicy.approved .strict p)
    return kind
  | ["callerPolicy"] => do
    guard (headerOK header)
    let .ok ts := CallerPolicy.lex body | none
    let p ← CallerPolicy.parse ts
    guard (CallerPolicy.approved .direct p)
    return kind
  | ["callerPolicyDynamic"] => do
    guard (headerOK header)
    let .ok ts := CallerPolicy.lex body | none
    let p ← CallerPolicy.parse ts
    guard (CallerPolicy.approved .generated p)
    return kind
  | ["callerLegacy"] => do
    guard (headerOK header)
    let .ok ts := CallerPolicy.lex body | none
    let p ← CallerPolicy.parse ts
    guard (CallerPolicy.approved .legacy p)
    return kind
  | ["callerLegacyDynamic"] => do
    guard (headerOK header)
    let .ok ts := CallerPolicy.lex body | none
    let p ← CallerPolicy.parse ts
    guard (CallerPolicy.approved .legacyGenerated p)
    return kind
  | ["classPoison"] => do
    guard (headerOK header)
    let .ok ts := ClassPoison.lex body | none
    let p ← ClassPoison.parse ts
    guard (ClassPoison.approved p)
    return kind
  | ["classLabels"] => do
    guard (headerOK header)
    let .ok ts := ClassLabels.lex body | none
    let p ← ClassLabels.parse ts
    guard (ClassLabels.approved p)
    return kind
  | ["classCaptureArgs"] => do
    guard (headerOK header)
    let .ok ts := ClassCaptureArgs.lex body | none
    let p ← ClassCaptureArgs.parse ts
    guard (ClassCaptureArgs.approved p)
    return kind
  | ["classForwardArgs"] => do
    guard (headerOK header)
    let .ok ts := ClassForwardArgs.lex body | none
    let p ← ClassForwardArgs.parse ts
    guard (ClassForwardArgs.approved p)
    return kind
  | ["simpleFormal"] => do
    guard (headerOK header)
    let .ok ts := SimpleFormal.lex body | none
    let p ← SimpleFormal.parse ts
    guard (SimpleFormal.approved p)
    return kind
  | ["simpleFormalEval"] => do
    guard (headerOK header)
    let .ok ts := SimpleFormalEval.lex body | none
    let p ← SimpleFormalEval.parse ts
    guard (SimpleFormalEval.approved p)
    return kind
  | ["immediateCalls"] => do
    guard (headerOK header)
    let .ok ts := ImmediateCalls.lex body | none
    let p ← ImmediateCalls.parse ts
    guard (ImmediateCalls.approved p)
    return kind
  | ["scriptReceiver"] => do
    guard (headerOK header)
    let .ok ts := ScriptReceiver.lex body | none
    let p ← ScriptReceiver.parse ts
    guard (ScriptReceiver.approved .plain p)
    return kind
  | ["scriptReceiverSloppy"] => do
    guard (headerOK header)
    let .ok ts := ScriptReceiver.lex body | none
    let p ← ScriptReceiver.parse ts
    guard (ScriptReceiver.approved .sloppy p)
    return kind
  | ["scriptReceiverDynamic"] => do
    guard (headerOK header)
    let .ok ts := ScriptReceiver.lex body | none
    let p ← ScriptReceiver.parse ts
    guard (ScriptReceiver.approved .dynamic p)
    return kind
  | ["annexEscape"] => do
    guard (headerOK header)
    let .ok ts := AnnexEscape.lex body | none
    let p ← AnnexEscape.parse ts
    guard (AnnexEscape.approved p)
    return kind
  | ["annexEscapeScalar"] => do
    guard (headerOK header)
    let .ok ts := AnnexEscapeScalar.lex body | none
    let p ← AnnexEscapeScalar.parse ts
    guard (AnnexEscapeScalar.approved p)
    return kind
  | ["annexEscapeSurface"] => do
    guard (headerOK header)
    let .ok ts := AnnexEscapeSurface.lex body | none
    let p ← AnnexEscapeSurface.parse ts
    guard (AnnexEscapeSurface.approved false p)
    return kind
  | ["annexEscapeSurfaceProperty"] => do
    guard (headerOK header)
    let .ok ts := AnnexEscapeSurface.lex body | none
    let p ← AnnexEscapeSurface.parse ts
    guard (AnnexEscapeSurface.approved true p)
    return kind
  | ["annexEscapeHooks"] => do
    guard (headerOK header)
    let .ok ts := AnnexEscapeHooks.lex body | none
    let p ← AnnexEscapeHooks.parse ts
    guard (AnnexEscapeHooks.approved p)
    return kind
  | ["tailPositionStrict"] => do
    guard (headerOK header)
    let .ok ts := TailPosition.lex body | none
    let p ← TailPosition.parse ts
    guard (TailPosition.succeeds true p)
    return kind
  | ["asyncSum"] => do
    guard (headerOK header)
    let .ok ts := AsyncSum.lex body | none
    let p ← AsyncSum.parse ts
    guard (AsyncSum.approved p)
    return kind
  | ["asyncErmClosed"] => do
    guard (headerOK header)
    let .ok ts := ErmClosed.lex body | none
    let p ← ErmClosed.parse ts
    guard (ErmClosed.approved p)
    return kind
  | ["asyncErmOrder"] => do
    guard (headerOK header)
    let .ok ts := ErmOrder.lex body | none
    let p ← ErmOrder.parse ts
    guard (ErmOrder.approved p)
    return kind
  | ["asyncErmState"] => do
    guard (headerOK header)
    let .ok ts := ErmState.lex body | none
    let p ← ErmState.parse ts
    guard (ErmState.approved p)
    return kind
  | ["asyncErmFailure"] => do
    guard (headerOK header)
    let .ok ts := ErmFailure.lex body | none
    let p ← ErmFailure.parse ts
    guard (ErmFailure.approved p)
    return kind
  | ["asyncErmAbrupt"] => do
    guard (headerOK header)
    let .ok ts := ErmAbrupt.lex body | none
    let p ← ErmAbrupt.parse ts
    guard (ErmAbrupt.approved p)
    return kind
  | ["asyncErmSuppressed"] => do
    guard (headerOK header)
    let .ok ts := ErmSuppressed.lex body | none
    let p ← ErmSuppressed.parse ts
    guard (ErmSuppressed.approved p)
    return kind
  | ["asyncErmFlow"] => do
    guard (headerOK header)
    let .ok ts := ErmFlow.lex body | none
    let p ← ErmFlow.parse ts
    guard (ErmFlow.approved p)
    return kind
  | ["asyncErmLoop"] => do
    guard (headerOK header)
    let .ok ts := ErmLoop.lex body | none
    let p ← ErmLoop.parse ts
    guard (ErmLoop.approved p)
    return kind
  | ["asyncErmYield"] => do
    guard (headerOK header)
    let .ok ts := ErmYield.lex body | none
    let p ← ErmYield.parse ts
    guard (ErmYield.approved p)
    return kind
  | ["asyncErmDiscard"] => do
    guard (headerOK header)
    let .ok ts := ErmDiscard.lex body | none
    let p ← ErmDiscard.parse ts
    guard (ErmDiscard.approved p)
    return kind
  | ["asyncHarnessDone"] => do
    guard (headerOK header)
    let .ok ts := AsyncSelfDone.lex body | none
    let p ← AsyncSelfDone.parse ts
    guard (AsyncSelfDone.approved false p)
    return kind
  | ["asyncHarnessDoneArray"] => do
    guard (headerOK header)
    let .ok ts := AsyncSelfDone.lex body | none
    let p ← AsyncSelfDone.parse ts
    guard (AsyncSelfDone.approved true p)
    return kind
  | ["asyncHarnessThrow"] => do
    guard (headerOK header)
    let .ok ts := AsyncSelfThrow.lex body | none
    let p ← AsyncSelfThrow.parse ts
    guard (AsyncSelfThrow.approved false p)
    return kind
  | ["asyncHarnessThrowRealm"] => do
    guard (headerOK header)
    let .ok ts := AsyncSelfThrow.lex body | none
    let p ← AsyncSelfThrow.parse ts
    guard (AsyncSelfThrow.approved true p)
    return kind
  | ["asyncHarnessThrowWait"] => do
    guard (headerOK header)
    let .ok ts := AsyncSelfWait.lex body | none
    let p ← AsyncSelfWait.parse ts
    guard (AsyncSelfWait.approved p)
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
