import ReplayBasis
import Test262ClassicFor
import Test262ForInAccumulate
import Test262ForInEval
import Test262ForInGuard
import Test262ForInReturn
import Test262ForInHead
import Test262ForInScope
import Test262ForInOrder
import Test262OptionalLoop
import Test262UsingOf
import Test262AsyncOptionalAwait
import Test262AsyncInterleaved
import Test262ForOfUsing
import Test262ForOfResize
import Test262ForOfAssign
import Test262ForOfValues
import Test262ForOfScope
import Test262ForOfArray
import Test262ForOfArguments
import Test262ForOfLive
import Test262ForOfTyped
import Test262ForOfSuspend
import Test262ForOfResult
import Test262ForOfClose
import Test262ForOfRead

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "forOfAbrupt%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported loop token"
  let some p := ForOf.abrupt.read ts | throwError "invalid loop syntax"
  return Lean.toExpr (ts,p)

elab "forOfClose%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported loop token"
  let some p := ForOf.Close.profile.read ts | throwError "invalid loop syntax"
  return Lean.toExpr (ts,p)

elab "forOfResult%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.ResultAccess.lex body | throwError "unsupported result token"
  let some p := ForOf.ResultAccess.read ts | throwError "invalid result test syntax"
  return Lean.toExpr (ts,p)

elab "forOfSuspend%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported loop token"
  let some p := ForOf.Suspend.profile.read ts | throwError "invalid loop syntax"
  return Lean.toExpr (ts,p)

elab "forOfTyped%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported loop token"
  let some p := ForOf.Typed.profile.read ts | throwError "invalid loop syntax"
  return Lean.toExpr (ts,p)

elab "forOfLive%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.Live.lex body | throwError "unsupported live token"
  let some p := ForOf.Live.read ts | throwError "invalid live iteration test syntax"
  return Lean.toExpr (ts,p)

elab "forOfArguments%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.Arguments.lex body | throwError "unsupported argument token"
  let some p := ForOf.Arguments.read ts | throwError "invalid arguments iteration test syntax"
  return Lean.toExpr (ts,p)

elab "forOfArray%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported array token"
  let some p := ForOf.Sparse.read ts | throwError "invalid array iteration test syntax"
  return Lean.toExpr (ts,p)

elab "forOfScope%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported scope token"
  let some p := ForOf.Lexical.read .both ts | throwError "invalid lexical iteration test syntax"
  return Lean.toExpr (ts,p)

elab "forOfScopeSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported scope token"
  let some p := ForOf.Lexical.read .sloppy ts | throwError "invalid lexical iteration test syntax"
  return Lean.toExpr (ts,p)

elab "forOfScopeEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported scope token"
  let some p := ForOf.Lexical.read .eval ts | throwError "invalid lexical iteration test syntax"
  return Lean.toExpr (ts,p)

elab "forOfValues%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported loop token"
  let some p := ForOf.Sequence.profile.read ts | throwError "invalid loop syntax"
  return Lean.toExpr (ts,p)

elab "forOfAssign%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.Target.lex body | throwError "unsupported head target token"
  let some p := ForOf.Target.read ts | throwError "invalid head assignment test syntax"
  return Lean.toExpr (ts,p)

elab "forOfResize%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.Resize.lex body | throwError "unsupported resize token"
  let some p := ForOf.Resize.parse ts | throwError "invalid resize test syntax"
  return Lean.toExpr (ts,p)

elab "forOfUsingDraft%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported resource token"
  let some p := ForOf.Using.parse .ordinary ts | throwError "invalid resource iteration syntax"
  return Lean.toExpr (ts,p)

elab "asyncForOfUsingDraft%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported resource token"
  let some p := ForOf.Using.parse .asyncScript ts | throwError "invalid resource iteration syntax"
  return Lean.toExpr (ts,p)

elab "moduleAsyncForOfUsingDraft%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported resource token"
  let some p := ForOf.Using.parse .asyncModule ts | throwError "invalid resource iteration syntax"
  return Lean.toExpr (ts,p)

elab "asyncInterleaved%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Interleaved.lex body | throwError "unsupported async interleaving token"
  let some p := Interleaved.parse ts | throwError "invalid async interleaving test syntax"
  return Lean.toExpr (ts,p)

elab "asyncOptionalAwait%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Optional.lex body | throwError "unsupported optional iteration token"
  let some p := OptionalAwait.parse ts | throwError "invalid optional iteration test syntax"
  return Lean.toExpr (ts,p)

elab "usingLookaheadDraft%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported draft using token"
  let some p := UsingOf.parse ts | throwError "invalid draft using test syntax"
  return Lean.toExpr (ts,p)

elab "optionalLoop%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Optional.lex body | throwError "unsupported optional iteration token"
  let some p := OptionalLoop.parse ts | throwError "invalid optional iteration test syntax"
  return Lean.toExpr (ts,p)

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
