import ReplayBasis
import Test262DateClockPair

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

structure DateClockPairChunks where
  c0 : Asi.Chunk.Piece
  c1 : Asi.Chunk.Piece
  c2 : Asi.Chunk.Piece
  c3 : Asi.Chunk.Piece
  c4 : Asi.Chunk.Piece
  c5 : Asi.Chunk.Piece
  c6 : Asi.Chunk.Piece
  c7 : Asi.Chunk.Piece
  program : DateClockPair.Program
  deriving Lean.ToExpr

elab "dateClockPairSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Asi.lexAll body | throwError "unsupported DateClockPair Script token"
  let some p := DateClockPair.parse ts | throwError "invalid DateClockPair Script test syntax"
  let mut chars := JsProof.bytes body
  let divide := chars.length > 200
  let mut line := false
  let mut pieces : Array Asi.Chunk.Piece := #[]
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
        let some (q,tail) := Asi.Scan.read line c cs | throwError "unsupported Alias lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := Asi.Chunk.block ticks initial start
      | throwError "invalid Alias block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid Alias UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7] := pieces.toList | throwError "incomplete Alias partition"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (DateClockPairChunks.mk c0 c1 c2 c3 c4 c5 c6 c7 p))
