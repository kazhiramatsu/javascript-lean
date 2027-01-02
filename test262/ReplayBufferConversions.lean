import ReplayBasis
import JModelImmutableConversionFile
import Test262BufferConversions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

-- The extractor cannot supply either source bytes or a successful row by fiat.
-- Each row gets its own kernel equality. The full grid theorem uses these rows.
open Lean Meta in
elab "bufferConversions%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some p := BufferConversions.read body | throwError "invalid BufferConversions spelling"
  let f := toExpr p.family
  let mut sheet := mkApp (mkConst ``BufferConversions.empty) f
  for entry in p.rows.reverse do
    let e := toExpr entry
    let lhs := mkApp2 (mkConst ``BufferConversions.allowed) f e
    let rhs := mkConst ``Bool.true
    let ty ← mkEq lhs rhs
    let proof ← mkAuxLemma [] ty (← mkEqRefl rhs)
    sheet := mkApp4 (mkConst ``BufferConversions.prepend) f e (mkConst proof) sheet
  return mkApp2 (mkConst ``BufferConversions.Packet.mk) f sheet
