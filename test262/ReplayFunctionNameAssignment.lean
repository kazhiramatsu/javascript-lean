import ReplayBasis
import Test262FunctionNameAssignment

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

structure FunctionNameAssignmentChunks where
  c0 : SmScanner.Piece
  c1 : SmScanner.Piece
  c2 : SmScanner.Piece
  c3 : SmScanner.Piece
  c4 : SmScanner.Piece
  c5 : SmScanner.Piece
  c6 : SmScanner.Piece
  c7 : SmScanner.Piece
  program : FunctionNameAssignment.Program
  layout : FunctionNameAssignment.Layout
  chain : FunctionNameAssignment.Scan
  s1 : String
  s2 : String
  s3 : String
  s4 : String
  deriving Lean.ToExpr

elab "functionNameAssignmentSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmScanner.lex FunctionNameAssignment.scheme body | throwError "unsupported FunctionNameAssignment Script token"
  let some layout := FunctionNameAssignment.layout ts | throwError "invalid Script layout"
  let some p := FunctionNameAssignment.decode layout | throwError "invalid FunctionNameAssignment Script test syntax"
  let some chain := FunctionNameAssignment.propose layout.a | throwError "assignment source partition"
  let mut chars := JsProof.bytes body
  let divide := chars.length > 200
  let mut line := false
  let mut pieces : Array SmScanner.Piece := #[]
  for i in [:8] do
    let start := chars
    let initial := line
    let len := start.length
    let target := len - len / (8-i)
    let mut ticks := 0
    let terminal := i == 7
    if divide || terminal then
      while !chars.isEmpty && (terminal || chars.length > target || chars.head? != some '\n') do
        let c :: cs := chars | throwError "unexpected name assignment checkpoint"
        let some (q,tail) := FunctionNameAssignment.piece line c cs | throwError "unsupported name assignment lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := SmScanner.block FunctionNameAssignment.scheme ticks initial start
      | throwError "invalid name assignment block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid name assignment UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7] := pieces.toList | throwError "incomplete name assignment partition"
  let s3 := c6.before c7.text
  let s2 := c4.before (c5.before s3)
  let s1 := c2.before (c3.before s2)
  let s4 := c1.before s1
  return Lean.ShareCommon.shareCommon (Lean.toExpr (FunctionNameAssignmentChunks.mk c0 c1 c2 c3 c4 c5 c6 c7 p layout chain s1 s2 s3 s4))
