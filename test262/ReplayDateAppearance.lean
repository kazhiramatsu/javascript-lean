import ReplayBasis
import Test262DateAppearanceCuts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

structure DateAppearanceChunks where
  c0 : FunctionAlias.Chunk.Piece
  c1 : FunctionAlias.Chunk.Piece
  c2 : FunctionAlias.Chunk.Piece
  c3 : FunctionAlias.Chunk.Piece
  c4 : FunctionAlias.Chunk.Piece
  c5 : FunctionAlias.Chunk.Piece
  c6 : FunctionAlias.Chunk.Piece
  c7 : FunctionAlias.Chunk.Piece
  program : DateAppearance.Program
  marks : List Nat
  deriving Lean.ToExpr

elab "dateAppearanceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAlias.lex body | throwError "unsupported DateAppearance Script token"
  let some p := DateAppearance.parse ts | throwError "invalid DateAppearance Script test syntax"
  let mut chars := JsProof.bytes body
  let divide := chars.length > 200
  let mut line := false
  let mut pieces : Array FunctionAlias.Chunk.Piece := #[]
  for i in [:8] do
    let start := chars
    let initial := line
    let len := start.length
    let target := len - len / (8-i)
    let mut ticks := 0
    let terminal := i == 7
    if divide || terminal then
      while !chars.isEmpty && (terminal || chars.length > target || chars.head? != some '\n') do
        let c :: cs := chars | throwError "unexpected Alias checkpoint"
        let some (q,tail) := FunctionAlias.piece line c cs | throwError "unsupported Alias lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := FunctionAlias.Chunk.block ticks initial start
      | throwError "invalid Alias block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid Alias UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7] := pieces.toList | throwError "incomplete Alias partition"
  let input := DateAppearance.Cuts.start ts
  let some marks := DateAppearance.Cuts.mark input.length 16 input
    | throwError "invalid DateAppearance checkpoint"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (DateAppearanceChunks.mk c0 c1 c2 c3 c4 c5 c6 c7 p marks))
