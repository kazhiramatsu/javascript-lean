import ReplayBasis
import Test262MathSqrt

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta in
elab "mathSqrtCertificate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok lines := MathSqrt.lex body | throwError "unsupported MathSqrt source"
  let prove := fun (lhs rhs : Expr) => do
    let ty ← mkEq lhs rhs
    let name ← mkAuxLemma [] ty (← mkEqRefl rhs)
    pure (mkConst name)
  let mut level : Array Expr := #[]
  for line in lines.rows do
    let some it := MathSqrt.decode line | throwError "unsupported MathSqrt line {level.size + 1}"
    let text := toExpr line
    let value := toExpr it
    let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``MathSqrt.Row) value
    let parsed ← prove (mkApp (mkConst ``MathSqrt.decode) text) target
    let checked ← prove (mkApp (mkConst ``MathSqrt.Row.valid) value) (mkConst ``Bool.true)
    level := level.push (mkApp4 (mkConst ``MathSqrt.leaf) text value parsed checked)
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut upper : Array Expr := #[]
    for i in [:level.size:2] do
      let left := level[i]!
      if i+1 < level.size then
        upper := upper.push (mkApp2 (mkConst ``MathSqrt.join) left level[i+1]!)
      else
        upper := upper.push left
    level := upper
  let some cert := level[0]? | throwError "empty MathSqrt input"
  return mkApp3 (mkConst ``MathSqrt.Certificate.mk) (toExpr lines.leading) cert (toExpr lines.trailing)
