import ReplayBasis
import Test262KeyedValidSegments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta in
elab "keyedValidSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let first :: blocks := body.splitOn "\n{" | throwError "missing keyedValid declarations"
  let lines := first.splitOn "\n" ++ blocks.map (fun t => "{" ++ t)
  let mut pieces := []
  let mut lineIndex : Nat := 0
  for text in lines do
    let some token := KeyedValid.Segments.decode text |
      throwError "unsupported keyedValid slice {lineIndex}"
    let literal := toExpr text
    let item := toExpr token
    let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``KeyedValid.Segments.Item) item
    let lhs := mkApp (mkConst ``KeyedValid.Segments.decode) literal
    let goal ← mkEq lhs target
    let checked ← mkAuxLemma [] goal (← mkEqRefl target)
    pieces := mkApp3 (mkConst ``KeyedValid.Segments.Certified.mk)
      literal item (mkConst checked) :: pieces
    lineIndex := lineIndex + 1
  mkListLit (mkConst ``KeyedValid.Segments.Certified) pieces.reverse

elab "keyedValidNaNSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedValid.lexAll body | throwError "unsupported keyedValidNaN token"
  let some p := KeyedValid.NanInputs.parse ts | throwError "unsupported keyedValidNaN script"
  return Lean.toExpr (ts,p)
