import Test262ReplayFragments
import ReplayBasis
import Test262RegExpBufferStart

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

namespace JsProof.Test262.RegExpBufferStartReplay
open Lean Meta

-- Keep a literal allocation and all its writes and tests in the same
-- checked leaf. Only the prior declaration bit crosses a leaf boundary.
def partition (body : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut rows : Array String := #[]
  let mut started := false
  for row in body.splitOn "\n" do
    let text := row.trimAsciiStart
    if text.startsWith "var re " || text.startsWith "re =" ||
        (text.startsWith "assert" && !row.contains "re.test(") then
      if started then
        out := out.push (String.intercalate "\n" rows.toList)
        rows := #[]
      started := true
    rows := rows.push row
  return out.push (String.intercalate "\n" rows.toList)

def assemble (parts : Array String) (lo hi : Nat) (x : Bool) :
    Nat → MetaM (String × Bool × Lean.Expr)
  | 0 => throwError "empty start assertion segment"
  | fuel+1 => do
    if hi ≤ lo + 1 then
      let s := parts[lo]!
      let some y := RegExpBufferStart.validate s x |
        throwError "unsupported start assertion segment {lo}"
      let raw := mkStrLit s
      let exam := mkApp2 (mkConst ``RegExpBufferStart.validate) raw (toExpr x)
      let answer := toExpr (some y)
      let eq ← mkEq exam answer
      let proof ← mkAuxLemma [] eq (← mkEqRefl answer)
      return (s,y,mkApp4 (mkConst ``RegExpBufferStart.checked)
        raw (toExpr x) (toExpr y) (mkConst proof))
    let mid := (lo + hi) / 2
    let (s,y,p) ← assemble parts lo mid x fuel
    let (t,z,q) ← assemble parts mid hi y fuel
    let full := s ++ "\n" ++ t
    let same ← ReplayFragments.joinText s ("\n" ++ t)
    let joined := mkAppN (mkConst ``RegExpBufferStart.combine)
      #[mkStrLit s,mkStrLit t,mkStrLit full,toExpr x,toExpr y,toExpr z,p,q,same]
    let goal := mkApp3 (mkConst ``RegExpBufferStart.Segment) (mkStrLit full) (toExpr x) (toExpr z)
    let proof ← mkAuxLemma [] goal joined
    return (full,z,mkConst proof)

elab "regExpBufferStartSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let parts := partition body
  let (full,state,proof) ← assemble parts 0 parts.size false (parts.size+1)
  return mkApp3 (mkConst ``RegExpBufferStart.complete) (mkStrLit full) (toExpr state) proof

end JsProof.Test262.RegExpBufferStartReplay
