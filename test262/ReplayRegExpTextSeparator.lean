import ReplayBasis
import Test262RegExpTextSeparator

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpTextSeparatorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut chunks : Array String := #[]
  let mut pending := ""
  let mut first := true
  for line in body.splitOn "\n" do
    if pending.utf8ByteSize >= 400 && (pending.endsWith ";" || pending.endsWith ";\r") then
      chunks := chunks.push pending
      pending := ""
    pending := pending ++ (if first then "" else "\n") ++ line
    first := false
  chunks := chunks.push pending
  if chunks.size > 16 then throwError "too many separator segments"
  let mut offset := 0
  let mut pieces : Array RegExpModifierParts.Slice := #[]
  for i in [:16] do
    let s := chunks[i]?.getD ""
    let width := s.utf8ByteSize
    let some ts := RegExpModifierParts.scanAt offset width s |
      throwError "unsupported RegExp separator token"
    pieces := pieces.push ⟨s,offset,width,ts⟩
    offset := offset + width
  let some program := RegExpTextSeparator.parse (RegExpModifierParts.tokens pieces.toList) |
    throwError "unsupported RegExp separator script"
  let block := RegExpTextSeparator.Cuts.size
  if program.length > 40 * block then throwError "too many separator calls"
  let mut cursor := RegExpTextSeparator.initial
  let mut deltas : Array WorldReplay.Delta := #[]
  for j in [:40] do
    let rows := (program.drop (j*block)).take block
    let some next := RegExpTextSeparator.run cursor rows |
      throwError "failed separator regexp observation"
    deltas := deltas.push ⟨next.nodes.drop cursor.nodes.length⟩
    cursor := next
  return Lean.toExpr (pieces.toList,program,deltas.toList)
