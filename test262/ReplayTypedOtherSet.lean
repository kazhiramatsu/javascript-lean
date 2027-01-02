import ReplayBasis
import JModelTypedOtherFile
import Test262TypedOtherSet

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta in
elab "typedOtherSetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let prove := fun (lhs rhs : Expr) => do
    let ty ← mkEq lhs rhs
    let name ← mkAuxLemma [] ty (← mkEqRefl rhs)
    pure (mkConst name)
  let mut level : Array (String × Expr) := #[]
  let mut tokens : TypedOtherSet.Tokens := []
  for part in body.splitOn "\n\n" do
    let some ts := TypedOtherSet.fragment part |
      throwError "unsupported typedOtherSet statement {level.size}"
    let literal := toExpr part
    let proposal := ShareCommon.shareCommon (toExpr ts)
    let result := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedOtherSet.Tokens) proposal
    let evidence ← prove (mkApp (mkConst ``TypedOtherSet.fragment) literal) result
    let unit := mkApp3 (mkConst ``TypedOtherSet.leaf) literal proposal evidence
    level := level.push (part,unit)
    tokens := tokens ++ ts
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut next : Array (String × Expr) := #[]
    for i in [:level.size:2] do
      let (left,a) := level[i]!
      if i+1 < level.size then
        let (right,b) := level[i+1]!
        let full := left ++ "\n\n" ++ right
        let raw := toExpr full
        let combine ← mkAppM ``String.append #[(← mkAppM ``String.append #[toExpr left,toExpr "\n\n"]),toExpr right]
        let evidence ← prove combine raw
        next := next.push (full,mkApp4 (mkConst ``TypedOtherSet.join) raw a b evidence)
      else next := next.push (left,a)
    level := next
  let some (_,tree) := level[0]? | throwError "empty typedOtherSet body"
  let some p := TypedOtherSet.parse tokens | throwError "unsupported typedOtherSet script"
  return ← mkAppM ``Prod.mk #[tree,ShareCommon.shareCommon (toExpr p)]
