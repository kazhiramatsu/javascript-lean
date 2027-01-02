import ReplayBasis
import Test262KeyedValidChunks
import FlowKeyedValidFile
import FlowKeyedValidNaN

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

namespace JsProof.Test262.KeyedValid.Chunks

/-- Carry the exact spelling with its derivation. The harness compares
the spelling in the theorem to the pinned file, including every LF. -/
structure Source (first : Bool) where
  body : String
  tree : Chunk first body

def leaf (first : Bool) (p : Compact.Piece) : Source first :=
  ⟨_, single first (start first p.raw) p rfl⟩

def join (first : Bool) (l : Source first) (r : Source false) : Source first :=
  ⟨_, pair first l.body r.body (concat l.body r.body) l.tree r.tree rfl⟩

end JsProof.Test262.KeyedValid.Chunks

open Lean Meta in
elab "keyedValidSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let first :: blocks := body.splitOn "\n{" | throwError "missing keyedValid declarations"
  let lines := first.splitOn "\n" ++ blocks.map (fun t => "{" ++ t)
  let prove := fun (lhs rhs : Expr) => do
    let ty ← mkEq lhs rhs
    let name ← mkAuxLemma [] ty (← mkEqRefl rhs)
    pure (mkConst name)
  let mut level : Array Expr := #[]
  for text in lines do
    let piece ← if let some p := KeyedValid.Compact.hint text then do
      let pat := toExpr p
      let safe ← prove (mkApp (mkConst ``KeyedValid.Compact.Pattern.safe) pat) (mkConst ``Bool.true)
      pure (mkApp2 (mkConst ``KeyedValid.Compact.formatted) pat safe)
    else do
      let some token := KeyedValid.Segments.decode text |
        throwError "unsupported keyedValid slice {level.size}"
      let literal := toExpr text
      let item := toExpr token
      let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``KeyedValid.Segments.Item) item
      let checked ← prove (mkApp (mkConst ``KeyedValid.Segments.decode) literal) target
      pure (mkApp3 (mkConst ``KeyedValid.Compact.literal) literal item checked)
    let unit := mkApp2 (mkConst ``KeyedValid.Chunks.leaf) (toExpr level.isEmpty) piece
    level := level.push unit
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut next : Array Expr := #[]
    for i in [:level.size:2] do
      let left := level[i]!
      if i+1 < level.size then
        next := next.push (mkApp3 (mkConst ``KeyedValid.Chunks.join) (toExpr (i == 0))
          left level[i+1]!)
      else
        next := next.push left
    level := next
  let some tree := level[0]? | throwError "empty keyedValid body"
  return tree

elab "keyedValidNaNSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedValid.lexAll body | throwError "unsupported keyedValidNaN token"
  let some p := KeyedValid.NanInputs.parse ts | throwError "unsupported keyedValidNaN script"
  return Lean.toExpr (ts,p)
