import ReplayBasis
import JModelAsyncHelperFile
import JModelAsyncScriptFile
import JModelAsyncClose
import JModelAsyncForYield
import JModelAsyncTicks
import JModelAsyncForAwait
import JModelAsyncCounterFile
import Test262PromiseSpecSource
import Test262AsyncConstructRules
import Test262AsyncConstructRealmScript
import Test262AsyncReentryRules
import Test262AsyncFromHelpers
import Test262AsyncFromSync
import Test262AsyncForbidden
import Test262AsyncYieldStar
import Test262AsyncSpreadRules
import Test262Async
import Test262AsyncGen
import Test262AsyncClose
import Test262AsyncLet
import Test262AsyncHeadRules
import Test262AsyncNullRules
import Test262AsyncTicks
import Test262AsyncForYield
import Test262PromiseMethod
import FlowAsyncGenFile
import FlowAsyncPromiseMethodFile
import FlowAsyncYieldStarFile
import FlowAsyncForbiddenFile
import FlowAsyncSpreadFile
import FlowAsyncConstructFile
import FlowAsyncReentryFile
import FlowAsyncFromFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Async.lexAll body | throwError "unsupported async token"
  let some p := Async.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncGenSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncGen.lexAll body | throwError "unsupported async token"
  let some p := AsyncGen.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncCloseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncClose.lexAll body | throwError "unsupported async token"
  let some p := AsyncClose.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncLetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncLet.lexAll body | throwError "unsupported async token"
  let some p := AsyncLet.parse false ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncHeadSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncHead.lexAll body | throwError "unsupported async token"
  let some p := AsyncHead.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncNullSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncNull.lexAll body | throwError "unsupported async token"
  let some p := AsyncNull.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncTicksSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncTicks.lexAll body | throwError "unsupported async token"
  let some p := AsyncTicks.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncForYieldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncForYield.lexAll body | throwError "unsupported async token"
  let some p := AsyncForYield.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "promiseMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseMethod.lexAll body | throwError "unsupported Promise method token"
  let some p := PromiseMethod.parse ts | throwError "unsupported Promise method script"
  return Lean.toExpr (ts, p)

elab "asyncSpreadSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncSpread.lexAll body | throwError "unsupported token"
  let some p := AsyncSpread.parse ts | throwError "unsupported async spread script"
  return Lean.toExpr (ts, p)

-- The proposal includes lexer checkpoints. Each is independently verified
-- for every possible trailing byte list, then joined by a generic theorem.
structure YieldStarChunks where
  c0 : AsyncYieldStar.Piece
  c1 : AsyncYieldStar.Piece
  c2 : AsyncYieldStar.Piece
  c3 : AsyncYieldStar.Piece
  program : AsyncYieldStar.Program
  deriving Lean.ToExpr

elab "asyncYieldStarSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncYieldStar.lexAll body | throwError "unsupported token"
  let some p := AsyncYieldStar.parse ts | throwError "unsupported async yield-star script"
  let mut chars := JsProof.bytes body
  let mut atLine := false
  let mut pieces : Array AsyncYieldStar.Piece := #[]
  for i in [:4] do
    let start := chars
    let len := start.length
    let target := len - len / (4-i)
    let flag := atLine
    let mut ticks := 0
    let mut safe := true
    while chars.length > target || (!chars.isEmpty && !safe) do
      let c :: cs := chars | throwError "unexpected lexer boundary"
      let some (q,tail) := AsyncYieldStar.extra atLine c cs | throwError "unsupported lexeme"
      safe := JsProof.whitespace c || c == ';'
      chars := tail
      atLine := q.after
      ticks := ticks + 1
    let some (tokens,_,_) := AsyncYieldStar.block ticks flag start | throwError "bad checkpoint"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "bad UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,atLine,tokens⟩
  let [c0,c1,c2,c3] := pieces.toList | throwError "missing checkpoint"
  return Lean.toExpr (YieldStarChunks.mk c0 c1 c2 c3 p)

elab "asyncForbiddenSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncForbidden.lexAll body | throwError "unsupported asyncForbidden token"
  let some p := AsyncForbidden.parse ts | throwError "unsupported asyncForbidden script"
  return Lean.toExpr (ts,p)

elab "asyncFromSyncSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromSync.lexAll body | throwError "unsupported asyncFromSync token"
  let some p := AsyncFromSync.parse ts | throwError "unsupported asyncFromSync script"
  return Lean.toExpr (ts,p)

elab "asyncFromHelpersSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFromHelpers.lexAll body | throwError "unsupported asyncFromHelpers token"
  let some p := AsyncFromHelpers.parse ts | throwError "unsupported asyncFromHelpers script"
  return Lean.toExpr (ts,p)

elab "asyncReentrySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncReentry.lexAll body | throwError "unsupported asyncReentry token"
  let some p := AsyncReentry.parse ts | throwError "unsupported asyncReentry script"
  return Lean.toExpr (ts,p)


elab "asyncConstructSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncConstruct.lexAll body | throwError "unsupported asyncConstruct token"
  let some p := AsyncConstruct.parse ts | throwError "unsupported asyncConstruct script"
  return Lean.toExpr (ts,p)


elab "foreignConstructSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncConstruct.lexAll body | throwError "unsupported asyncConstruct token"
  let some p := AsyncConstruct.Foreign.parseSource ts | throwError "unsupported asyncConstruct script"
  return Lean.toExpr (ts,p)
