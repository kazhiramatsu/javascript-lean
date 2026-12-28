import ReplayBasis
import Test262RegExpEscape
import Test262RegExpEscapeParts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpEscapeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpEscape.lexAll body | throwError "unsupported token"
  let some ss := RegExpEscape.parse ts | throwError "unsupported RegExp.escape of a string script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpEscapePartsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut chunks : Array String := #[]
  let mut pending := ""
  let mut first := true
  for line in body.splitOn "\n" do
    if pending.utf8ByteSize >= 520 && pending.trimAsciiEnd.toString.endsWith ";" then
      chunks := chunks.push pending
      pending := ""
    pending := pending ++ (if first then "" else "\n") ++ line
    first := false
  chunks := chunks.push pending
  if chunks.size > 28 then throwError "too many escape segments"
  let mut offset := 0
  let mut env : RegExpEscape.Env := []
  let mut pieces : Array RegExpEscapeParts.Block := #[]
  for i in [:28] do
    let s := chunks[i]?.getD ""
    let width := s.utf8ByteSize
    let some ts := RegExpModifierParts.scanAt offset width s |
      throwError "unsupported RegExp.escape token"
    let some block := RegExpEscape.Parser.rows (env.map Prod.fst) true ts.length
        (ts.map Lex.Token.kind) | throwError "unsupported RegExp.escape statement"
    let some next := RegExpEscape.run env block | throwError "failed RegExp.escape observation"
    pieces := pieces.push ⟨⟨s,offset,width,ts⟩,block,next.take (next.length-env.length)⟩
    env := next
    offset := offset + width
  return Lean.toExpr pieces.toList
