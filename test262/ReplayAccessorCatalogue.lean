import ReplayBasis
import Test262AccessorCatalogue

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

structure CataloguePieces where
  c0 : AccessorCatalogue.Part
  c1 : AccessorCatalogue.Part
  c2 : AccessorCatalogue.Part
  c3 : AccessorCatalogue.Part
  c4 : AccessorCatalogue.Part
  c5 : AccessorCatalogue.Part
  c6 : AccessorCatalogue.Part
  c7 : AccessorCatalogue.Part
  c8 : AccessorCatalogue.Part
  c9 : AccessorCatalogue.Part
  c10 : AccessorCatalogue.Part
  c11 : AccessorCatalogue.Part
  c12 : AccessorCatalogue.Part
  c13 : AccessorCatalogue.Part
  c14 : AccessorCatalogue.Part
  c15 : AccessorCatalogue.Part
  c16 : AccessorCatalogue.Part
  c17 : AccessorCatalogue.Part
  c18 : AccessorCatalogue.Part
  c19 : AccessorCatalogue.Part
  c20 : AccessorCatalogue.Part
  c21 : AccessorCatalogue.Part
  c22 : AccessorCatalogue.Part
  c23 : AccessorCatalogue.Part
  deriving Lean.ToExpr

elab "accessorCatalogue%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut chars := JsProof.bytes body
  let mut line := false
  let mut pieces : Array AccessorCatalogue.Part := #[]
  for i in [:24] do
    let start := chars
    let initial := line
    let len := start.length
    let target := len - len / (24-i)
    let mut ticks := 0
    let terminal := i == 23
    while !chars.isEmpty && (terminal || chars.length > target || chars.head? != some '\n') do
      let c :: cs := chars | throwError "unexpected catalogue checkpoint"
      let some (q,tail) := FunctionAlias.piece line c cs | throwError "unsupported catalogue lexeme"
      chars := tail
      line := q.after
      ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n'
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := FunctionAlias.Chunk.block ticks initial start
      | throwError "invalid catalogue checkpoint"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid catalogue UTF-8 boundary"
    let some tests := AccessorCatalogue.parse tokens | throwError "invalid catalogue statement"
    pieces := pieces.push ⟨⟨text,ticks,line,tokens,boundary⟩,tests⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23] := pieces.toList | throwError "incomplete catalogue partition"
  return Lean.toExpr (CataloguePieces.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23)
