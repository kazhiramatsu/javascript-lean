import ReplayBasis
import Test262RegExpTrack
import Test262RegExpGroupView
import Test262RegExpNameReplaceParts
import Test262RegExpShield

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpTrackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpTrack.lexAll body | throwError "unsupported token"
  let some ss := RegExpTrack.parse ts | throwError "unsupported RegExp tracked capture script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpNameScan.first a,RegExpNameScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpGroupViewSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpGroupView.lexAll body | throwError "unsupported token"
  let some ss := RegExpGroupView.parse ts | throwError "unsupported RegExp group keys and spans script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpNameScan.first a,RegExpNameScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpNameReplaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpNameReplace.lexAll body | throwError "unsupported token"
  let some ss := RegExpNameReplace.parse ts | throwError "unsupported RegExp direct symbol replacement script"
  let (a,b) := ArrayScan.chunks body
  let mut heap := RegExpNameReplace.initial
  let mut rest := ss
  let mut cuts : Array RegExpNameReplace.Block := #[]
  for k in [0:8] do
    let group := if k+1 == 8 then rest else rest.take 2
    let some next := RegExpNameReplace.execute group heap |
      throwError "rejected direct replacement statement"
    cuts := cuts.push ⟨group,next.nodes.drop heap.nodes.length⟩
    rest := rest.drop 2
    heap := next
  return Lean.toExpr (a,b,RegExpNameScan.first a,RegExpNameScan.second a b,ts,cuts.toList,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpShieldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpShield.lexAll body | throwError "unsupported token"
  let some ss := RegExpShield.parse ts | throwError "unsupported RegExp replacement with deleted methods and poisoned array slots script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
