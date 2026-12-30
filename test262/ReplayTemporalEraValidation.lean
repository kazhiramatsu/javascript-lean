import ReplayBasis
import Test262TemporalEraValidation
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalEraValidationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalEraValidation.lexAll body | throwError "unsupported era token"
  let some p := TemporalEraValidation.parse ts | throwError "invalid era program"
  let tokens := ShareCommon.shareCommon (toExpr ts)
  let prog := ShareCommon.shareCommon (toExpr p)
  let lexed ← prove (mkApp (mkConst ``TemporalEraValidation.lexAll) (toExpr body))
    (mkApp3 (mkConst ``Except.ok [.zero,.zero]) (mkConst ``JsProof.Diagnostic)
      (mkConst ``TemporalEraValidation.Tokens) tokens)
  let parsed ← prove (mkApp (mkConst ``TemporalEraValidation.parse) tokens)
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalEraValidation.Program) prog)
  let shape ← prove (mkApp (mkConst ``TemporalEraValidation.shape) prog) (toExpr true)
  let g := toExpr p.scenario
  let checkRows (yes : Bool) (rs : List TemporalEraValidation.Row) : MetaM Expr := do
    let mut acc := mkApp2 (mkConst ``TemporalEraValidation.nil) g (toExpr yes)
    let mut tail : List TemporalEraValidation.Row := []
    for a in rs.reverse do
      let ok ← prove (mkApp3 (mkConst ``TemporalEraValidation.checkRow) g
        (toExpr yes) (toExpr a)) (toExpr true)
      acc := mkApp6 (mkConst ``TemporalEraValidation.cons)
        g (toExpr yes) (toExpr a) (toExpr tail) ok acc
      tail := a :: tail
    return acc
  let good := mkApp4 (mkConst ``TemporalEraValidation.checked)
    prog shape (← checkRows true p.supported) (← checkRows false p.other)
  return ShareCommon.shareCommon <| mkApp6 (mkConst ``TemporalEraValidation.Snapshot.mk)
    (toExpr body) tokens prog lexed parsed good
