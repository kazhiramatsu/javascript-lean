import ReplayBasis
import Test262SmStrictProperties

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

structure SmStrictPropertiesChunks where
  c0 : SmScanner.Piece
  c1 : SmScanner.Piece
  c2 : SmScanner.Piece
  c3 : SmScanner.Piece
  c4 : SmScanner.Piece
  c5 : SmScanner.Piece
  c6 : SmScanner.Piece
  c7 : SmScanner.Piece
  c8 : SmScanner.Piece
  c9 : SmScanner.Piece
  c10 : SmScanner.Piece
  c11 : SmScanner.Piece
  c12 : SmScanner.Piece
  c13 : SmScanner.Piece
  c14 : SmScanner.Piece
  c15 : SmScanner.Piece
  c16 : SmScanner.Piece
  c17 : SmScanner.Piece
  c18 : SmScanner.Piece
  c19 : SmScanner.Piece
  c20 : SmScanner.Piece
  c21 : SmScanner.Piece
  c22 : SmScanner.Piece
  c23 : SmScanner.Piece
  c24 : SmScanner.Piece
  c25 : SmScanner.Piece
  c26 : SmScanner.Piece
  c27 : SmScanner.Piece
  c28 : SmScanner.Piece
  c29 : SmScanner.Piece
  c30 : SmScanner.Piece
  c31 : SmScanner.Piece
  program : SmStrictProperties.Program
  deriving Lean.ToExpr

elab "smStrictPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictProperties.lex body | throwError "unsupported SmStrictProperties Script token"
  let some p := SmStrictProperties.parse ts | throwError "invalid SmStrictProperties Script test syntax"
  let mut chars := JsProof.bytes body
  let divide := chars.length > 200
  let mut line := false
  let mut pieces : Array SmScanner.Piece := #[]
  for i in [:32] do
    let start := chars
    let initial := line
    let len := start.length
    let target := len - len / (32-i)
    let mut ticks := 0
    let terminal := i == 31
    if divide || terminal then
      while !chars.isEmpty && (terminal || chars.length > target || chars.head? != some '\n') do
        let c :: cs := chars | throwError "unexpected SM checkpoint"
        let some (q,tail) := SmStrictProperties.piece line c cs | throwError "unsupported SM lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := SmScanner.block SmStrictProperties.scheme ticks initial start
      | throwError "invalid SM block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid SM UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31] := pieces.toList | throwError "incomplete SM partition"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (SmStrictPropertiesChunks.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 p))
