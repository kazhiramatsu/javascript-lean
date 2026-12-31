import ReplayBasis
import Test262DateJSONSequence

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

structure DateJSONSequenceChunks where
  c0 : FunctionAlias.Chunk.Piece
  c1 : FunctionAlias.Chunk.Piece
  c2 : FunctionAlias.Chunk.Piece
  c3 : FunctionAlias.Chunk.Piece
  c4 : FunctionAlias.Chunk.Piece
  c5 : FunctionAlias.Chunk.Piece
  c6 : FunctionAlias.Chunk.Piece
  c7 : FunctionAlias.Chunk.Piece
  program : DateJSONSequence.Program
  u0 : List DateJSONSequence.Statement × DateJSONSequence.H
  u1 : List DateJSONSequence.Statement × DateJSONSequence.H
  u2 : List DateJSONSequence.Statement × DateJSONSequence.H
  u3 : List DateJSONSequence.Statement × DateJSONSequence.H
  u4 : List DateJSONSequence.Statement × DateJSONSequence.H
  u5 : List DateJSONSequence.Statement × DateJSONSequence.H
  u6 : List DateJSONSequence.Statement × DateJSONSequence.H
  u7 : List DateJSONSequence.Statement × DateJSONSequence.H
  u8 : List DateJSONSequence.Statement × DateJSONSequence.H
  u9 : List DateJSONSequence.Statement × DateJSONSequence.H
  u10 : List DateJSONSequence.Statement × DateJSONSequence.H
  u11 : List DateJSONSequence.Statement × DateJSONSequence.H
  s1 : String
  s2 : String
  s3 : String
  deriving Lean.ToExpr

elab "dateJSONSequenceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAlias.lex body | throwError "unsupported DateJSONSequence Script token"
  let some p := DateJSONSequence.parse ts | throwError "invalid DateJSONSequence Script test syntax"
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
  let s3 := c6.before c7.text
  let s2 := c4.before (c5.before s3)
  let s1 := c2.before (c3.before s2)
  let mut h := DateJSONSequence.output
  let mut ss := p.statements
  let mut runs : Array (List DateJSONSequence.Statement × DateJSONSequence.H) := #[]
  for i in [:12] do
    let mut k := 0
    let mut calls := 0
    for s in ss do
      if calls >= 2 && i+1 < 12 then break
      k := k + 1
      match s with
      | .borrowed .. | .capture => calls := calls + 1
      | _ => pure ()
    let rows := ss.take k
    let some t := DateJSONSequence.run h rows | throwError "failed DateJSONSequence statement"
    h := t
    ss := ss.drop k
    runs := runs.push (rows,t)
  let [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11] := runs.toList | throwError "invalid DateJSONSequence partition"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (DateJSONSequenceChunks.mk c0 c1 c2 c3 c4 c5 c6 c7 p u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 s1 s2 s3))
