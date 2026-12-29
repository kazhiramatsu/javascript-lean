import ReplayBasis
import Test262MathSum

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta in
elab "mathSumCertificate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok lines := MathSum.lex body | throwError "unsupported MathSum source"
  let prove := fun (lhs rhs : Expr) => do
    let ty ← mkEq lhs rhs
    let name ← mkAuxLemma [] ty (← mkEqRefl rhs)
    pure (mkConst name)
  let mut level : Array Expr := #[]
  for line in lines do
    let some it := MathSum.decode line | throwError "unsupported MathSum line {level.size + 1}"
    let text := toExpr line
    let value := toExpr it
    let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``MathSum.Item) value
    let parsed ← prove (mkApp (mkConst ``MathSum.decode) text) target
    let checked ← prove (mkApp (mkConst ``MathSum.check) value) (mkConst ``Bool.true)
    level := level.push (mkApp4 (mkConst ``MathSum.leaf) text value parsed checked)
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut upper : Array Expr := #[]
    for i in [:level.size:2] do
      let left := level[i]!
      if i+1 < level.size then
        upper := upper.push (mkApp2 (mkConst ``MathSum.join) left level[i+1]!)
      else
        upper := upper.push left
    level := upper
  let some cert := level[0]? | throwError "empty MathSum input"
  return cert
