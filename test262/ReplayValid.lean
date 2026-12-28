import ReplayBasis
import Test262KeyedValidChunks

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
  let prove := fun (lhs rhs : Expr) => do
    let ty ← mkEq lhs rhs
    let name ← mkAuxLemma [] ty (← mkEqRefl rhs)
    pure (mkConst name)
  let mut level : Array (String × Expr) := #[]
  for text in lines do
    let literal := toExpr text
    let piece ← if let some p := KeyedValid.Compact.hint text then do
      let pat := toExpr p
      let safe ← prove (mkApp (mkConst ``KeyedValid.Compact.Pattern.safe) pat) (mkConst ``Bool.true)
      let spells ← prove (mkApp (mkConst ``KeyedValid.Compact.Pattern.text) pat) literal
      pure (mkApp4 (mkConst ``KeyedValid.Chunks.formattedAt) literal pat safe spells)
    else do
      let some token := KeyedValid.Segments.decode text |
        throwError "unsupported keyedValid slice {level.size}"
      let item := toExpr token
      let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``KeyedValid.Segments.Item) item
      let checked ← prove (mkApp (mkConst ``KeyedValid.Segments.decode) literal) target
      pure (mkApp3 (mkConst ``KeyedValid.Compact.literal) literal item checked)
    let initial := level.isEmpty
    let raw := KeyedValid.Chunks.start initial text
    let edge ← prove (mkApp2 (mkConst ``KeyedValid.Chunks.start) (toExpr initial) literal) (toExpr raw)
    let leaf := mkApp4 (mkConst ``KeyedValid.Chunks.single) (toExpr initial) (toExpr raw) piece edge
    level := level.push (raw,leaf)
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut next : Array (String × Expr) := #[]
    for i in [:level.size:2] do
      let (a,left) := level[i]!
      if i+1 < level.size then
        let (b,right) := level[i+1]!
        let s := a ++ b
        let edge ← prove (mkApp2 (mkConst ``KeyedValid.Chunks.concat) (toExpr a) (toExpr b)) (toExpr s)
        let tree := mkApp7 (mkConst ``KeyedValid.Chunks.pair) (toExpr (i == 0))
          (toExpr a) (toExpr b) (toExpr s) left right edge
        next := next.push (s,tree)
      else
        next := next.push (a,left)
    level := next
  let some (s,tree) := level[0]? | throwError "empty keyedValid body"
  unless s == body do throwError "keyedValid source boundary"
  return tree

elab "keyedValidNaNSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedValid.lexAll body | throwError "unsupported keyedValidNaN token"
  let some p := KeyedValid.NanInputs.parse ts | throwError "unsupported keyedValidNaN script"
  return Lean.toExpr (ts,p)
