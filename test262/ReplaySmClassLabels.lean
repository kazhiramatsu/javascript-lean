import ReplayBasis
import Test262SmClassLabelsSplit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

structure SmClassLabelsChunks where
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
  c32 : SmScanner.Piece
  c33 : SmScanner.Piece
  c34 : SmScanner.Piece
  c35 : SmScanner.Piece
  c36 : SmScanner.Piece
  c37 : SmScanner.Piece
  c38 : SmScanner.Piece
  c39 : SmScanner.Piece
  c40 : SmScanner.Piece
  c41 : SmScanner.Piece
  c42 : SmScanner.Piece
  c43 : SmScanner.Piece
  c44 : SmScanner.Piece
  c45 : SmScanner.Piece
  c46 : SmScanner.Piece
  c47 : SmScanner.Piece
  c48 : SmScanner.Piece
  c49 : SmScanner.Piece
  c50 : SmScanner.Piece
  c51 : SmScanner.Piece
  c52 : SmScanner.Piece
  c53 : SmScanner.Piece
  c54 : SmScanner.Piece
  c55 : SmScanner.Piece
  r0 : SmClassLabels.Fragment
  r1 : SmClassLabels.Fragment
  r2 : SmClassLabels.Fragment
  r3 : SmClassLabels.Fragment
  r4 : SmClassLabels.Fragment
  r5 : SmClassLabels.Fragment
  r6 : SmClassLabels.Fragment
  r7 : SmClassLabels.Fragment
  r8 : SmClassLabels.Fragment
  r9 : SmClassLabels.Fragment
  last : SmClassLabels.World
  deriving Lean.ToExpr

elab "smClassLabelsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmClassLabels.lex body | throwError "unsupported SmClassLabels Script token"
  let some p := SmClassLabels.parse ts | throwError "invalid SmClassLabels Script test syntax"
  let some u := AsyncFromSync.take SmClassLabels.content ts | throwError "missing testName"
  let mut cursor := u
  let mut heap := SmClassLabels.initial
  let mut checked : Array SmClassLabels.Fragment := #[]
  for n in [9,10,9,10,9,10,9,10,9,10] do
    let some (commands,tail) := SmClassLabels.segment n cursor | throwError "unsupported class command"
    let some out := SmClassLabels.execute heap commands | throwError "class descriptor mismatch"
    checked := checked.push ⟨cursor,heap,commands⟩
    cursor := tail
    heap := out
  if !cursor.isEmpty || !SmClassLabels.ending p || !heap.helper then throwError "incomplete class execution"
  let mut chars := JsProof.bytes body
  let divide := chars.length > 200
  let mut line := false
  let mut pieces : Array SmScanner.Piece := #[]
  for i in [:56] do
    let start := chars
    let initial := line
    let len := start.length
    let target := len - len / (56-i)
    let mut ticks := 0
    let terminal := i == 55
    if divide || terminal then
      while !chars.isEmpty && (terminal || chars.length > target || chars.head? != some '\n') do
        let c :: cs := chars | throwError "unexpected SM checkpoint"
        let some (q,tail) := SmClassLabels.piece line c cs | throwError "unsupported SM lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := SmScanner.block SmClassLabels.scheme ticks initial start
      | throwError "invalid SM block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid SM UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let some c0 := pieces[0]? | throwError "incomplete SM partition"
  let some c1 := pieces[1]? | throwError "incomplete SM partition"
  let some c2 := pieces[2]? | throwError "incomplete SM partition"
  let some c3 := pieces[3]? | throwError "incomplete SM partition"
  let some c4 := pieces[4]? | throwError "incomplete SM partition"
  let some c5 := pieces[5]? | throwError "incomplete SM partition"
  let some c6 := pieces[6]? | throwError "incomplete SM partition"
  let some c7 := pieces[7]? | throwError "incomplete SM partition"
  let some c8 := pieces[8]? | throwError "incomplete SM partition"
  let some c9 := pieces[9]? | throwError "incomplete SM partition"
  let some c10 := pieces[10]? | throwError "incomplete SM partition"
  let some c11 := pieces[11]? | throwError "incomplete SM partition"
  let some c12 := pieces[12]? | throwError "incomplete SM partition"
  let some c13 := pieces[13]? | throwError "incomplete SM partition"
  let some c14 := pieces[14]? | throwError "incomplete SM partition"
  let some c15 := pieces[15]? | throwError "incomplete SM partition"
  let some c16 := pieces[16]? | throwError "incomplete SM partition"
  let some c17 := pieces[17]? | throwError "incomplete SM partition"
  let some c18 := pieces[18]? | throwError "incomplete SM partition"
  let some c19 := pieces[19]? | throwError "incomplete SM partition"
  let some c20 := pieces[20]? | throwError "incomplete SM partition"
  let some c21 := pieces[21]? | throwError "incomplete SM partition"
  let some c22 := pieces[22]? | throwError "incomplete SM partition"
  let some c23 := pieces[23]? | throwError "incomplete SM partition"
  let some c24 := pieces[24]? | throwError "incomplete SM partition"
  let some c25 := pieces[25]? | throwError "incomplete SM partition"
  let some c26 := pieces[26]? | throwError "incomplete SM partition"
  let some c27 := pieces[27]? | throwError "incomplete SM partition"
  let some c28 := pieces[28]? | throwError "incomplete SM partition"
  let some c29 := pieces[29]? | throwError "incomplete SM partition"
  let some c30 := pieces[30]? | throwError "incomplete SM partition"
  let some c31 := pieces[31]? | throwError "incomplete SM partition"
  let some c32 := pieces[32]? | throwError "incomplete SM partition"
  let some c33 := pieces[33]? | throwError "incomplete SM partition"
  let some c34 := pieces[34]? | throwError "incomplete SM partition"
  let some c35 := pieces[35]? | throwError "incomplete SM partition"
  let some c36 := pieces[36]? | throwError "incomplete SM partition"
  let some c37 := pieces[37]? | throwError "incomplete SM partition"
  let some c38 := pieces[38]? | throwError "incomplete SM partition"
  let some c39 := pieces[39]? | throwError "incomplete SM partition"
  let some c40 := pieces[40]? | throwError "incomplete SM partition"
  let some c41 := pieces[41]? | throwError "incomplete SM partition"
  let some c42 := pieces[42]? | throwError "incomplete SM partition"
  let some c43 := pieces[43]? | throwError "incomplete SM partition"
  let some c44 := pieces[44]? | throwError "incomplete SM partition"
  let some c45 := pieces[45]? | throwError "incomplete SM partition"
  let some c46 := pieces[46]? | throwError "incomplete SM partition"
  let some c47 := pieces[47]? | throwError "incomplete SM partition"
  let some c48 := pieces[48]? | throwError "incomplete SM partition"
  let some c49 := pieces[49]? | throwError "incomplete SM partition"
  let some c50 := pieces[50]? | throwError "incomplete SM partition"
  let some c51 := pieces[51]? | throwError "incomplete SM partition"
  let some c52 := pieces[52]? | throwError "incomplete SM partition"
  let some c53 := pieces[53]? | throwError "incomplete SM partition"
  let some c54 := pieces[54]? | throwError "incomplete SM partition"
  let some c55 := pieces[55]? | throwError "incomplete SM partition"
  let some r0 := checked[0]? | throwError "incomplete command partition"
  let some r1 := checked[1]? | throwError "incomplete command partition"
  let some r2 := checked[2]? | throwError "incomplete command partition"
  let some r3 := checked[3]? | throwError "incomplete command partition"
  let some r4 := checked[4]? | throwError "incomplete command partition"
  let some r5 := checked[5]? | throwError "incomplete command partition"
  let some r6 := checked[6]? | throwError "incomplete command partition"
  let some r7 := checked[7]? | throwError "incomplete command partition"
  let some r8 := checked[8]? | throwError "incomplete command partition"
  let some r9 := checked[9]? | throwError "incomplete command partition"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (SmClassLabelsChunks.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54 c55 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 heap))
