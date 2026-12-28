import ReplayBasis
import Test262RegExpPassage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values
open JsProof.Test262.RegExpPassage
open JsProof.Objects.RegExpPassage (Marker advance)

-- Proposals are untrusted. The kernel binds all bytes and checks
-- each offset against the matcher on the remaining input.
elab "regExpPassageSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let chars := source.toList
  let a := String.ofList (chars.takeWhile (· != '"'))
  let (operands,last) := cut [] (chars.dropWhile (· != '"'))
  let b := String.ofList last
  let some name := introName a | throwError "unsupported subject declaration"
  let some tokens := RegExpScan.continuation 0 b.utf8ByteSize b |
    throwError "unsupported loop tokens"
  let some plan := suffix name (tokens.map Lex.Token.kind) |
    throwError "unsupported loop syntax"
  let lines := ((String.ofList operands).splitOn "\n").toArray
  let width : Nat := 40
  let mut spans : Array String := #[a]
  let mut items : Array (List Text) := #[]
  for i in [:width] do
    let lo := i * lines.size / width
    let hi := (i+1) * lines.size / width
    let mut raw := ""
    for k in [lo:hi] do
      raw := raw ++ (if k == 0 then "" else "\n") ++ lines[k]?.getD ""
    let some ws := decode (i+1 == width) raw |
      throwError "unsupported literal fragment"
    spans := spans.push raw
    items := items.push ws
  spans := spans.push b
  let mut marker : Marker := {}
  let mut parts : Array Piece := #[]
  for i in [:width] do
    let ws := items[i]?.getD []
    let later := blocks (items.toList.drop (i+1))
    let some next := advance plan.pattern marker (JsProof.Objects.RegExpPassage.join ws)
        (JsProof.Objects.RegExpPassage.join later) |
      throwError "non-progressing match"
    parts := parts.push ⟨spans[i+1]?.getD "",ws,next⟩
    marker := next
  let links : Array (Nat × Nat) := #[(0,1),(3,4),(2,43),(42,44),(5,6),(8,9),(7,47),(46,48),(45,49),(10,11),(13,14),(12,52),(51,53),(16,17),(15,55),(19,20),(18,57),(56,58),(54,59),(50,60),(21,22),(24,25),(23,63),(62,64),(26,27),(29,30),(28,67),(66,68),(65,69),(31,32),(34,35),(33,72),(71,73),(37,38),(36,75),(40,41),(39,77),(76,78),(74,79),(70,80)]
  for (i,j) in links do
    spans := spans.push (spans[i]?.getD "" ++ spans[j]?.getD "")
  let proposal : Proposal := ⟨a,name,parts.toList,b,tokens,plan,spans.toList.drop (width+2)⟩
  return Lean.toExpr proposal
