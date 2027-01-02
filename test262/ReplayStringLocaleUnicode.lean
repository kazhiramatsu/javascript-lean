import Test262ReplayFragments
import ReplayBasis
import Test262StringLocaleUnicode
import FlowClassStringLocaleUnicodeFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

namespace JsProof.Test262.StringLocaleUnicodeReplay
open Lean Meta

-- The partition is an untrusted memory optimization. Both each closed
-- assertion and the exact joining text are checked in the kernel.
def partition (body : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut block : Array String := #[]
  let mut seen := false
  for row in body.splitOn "\n" do
    if row.trimAsciiStart.startsWith "assert." then
      if seen then
        out := out.push (String.intercalate "\n" block.toList)
        block := #[]
      seen := true
    block := block.push row
  return out.push (String.intercalate "\n" block.toList)

def assemble (parts : Array String) (lo hi : Nat) : Nat → MetaM (String × Lean.Expr)
  | 0 => throwError "empty case section"
  | k+1 => do
    if hi ≤ lo + 1 then
      let text := parts[lo]!
      let exam := mkApp (mkConst ``StringLocaleUnicode.validate) (mkStrLit text)
      let eq ← mkEq exam (toExpr true)
      let proof ← mkAuxLemma [] eq (← mkEqRefl (toExpr true))
      return (text,mkApp2 (mkConst ``StringLocaleUnicode.checked) (mkStrLit text) (mkConst proof))
    let mid := (lo + hi) / 2
    let (a,p) ← assemble parts lo mid k
    let (b,q) ← assemble parts mid hi k
    let text := a ++ "\n" ++ b
    let eq ← ReplayFragments.joinText a ("\n" ++ b)
    let joined := mkApp6 (mkConst ``StringLocaleUnicode.Section.join_exact)
      (mkStrLit a) (mkStrLit b) (mkStrLit text) p q eq
    let proof ← mkAuxLemma [] (mkApp (mkConst ``StringLocaleUnicode.Section) (mkStrLit text)) joined
    return (text,mkConst proof)

elab "stringLocaleUnicodeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let parts := partition body
  let (_,proof) ← assemble parts 0 parts.size (parts.size + 1)
  return proof

end JsProof.Test262.StringLocaleUnicodeReplay
