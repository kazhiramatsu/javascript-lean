import ReplayBasis
import Test262WordTable

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

def wordTablePackage (tokens : Runtime.Tokens) (entries : WordTable.Entries) :=
  (tokens,entries)

open Lean Meta in
elab "wordTable%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WordTable.lex body | throwError "unsupported WordTable token"
  let some p := WordTable.parse ts | throwError "invalid WordTable test syntax"
  let xs := p.toArray
  let mut bundle := none
  for i in [:xs.size:6] do
    let ns := toExpr (xs.extract i (i+6)).toList
    let truth := mkConst ``Bool.true
    let ty ← mkEq (mkApp (mkConst ``WordTable.approved) ns) truth
    let proof ← mkAuxLemma [] ty (← mkEqRefl truth)
    let piece := mkApp2 (mkConst ``WordTable.Entries.mk) ns (mkConst proof)
    bundle := some (match bundle with
      | none => piece
      | some left => mkApp2 (mkConst ``WordTable.Entries.merge) left piece)
  let some result := bundle | throwError "empty variable list"
  return mkApp2 (mkConst ``wordTablePackage) (toExpr ts) result
