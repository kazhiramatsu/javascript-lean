import ReplayBasis
import Test262RegExpIdentifierError
import Test262RegExpNameAccess
import Test262RegExpNameMatchParts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpIdentifierErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpIdentifierError.lexAll body | throwError "unsupported token"
  let some ss := RegExpIdentifierError.parse ts | throwError "unsupported RegExp identifier errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpNameAccessSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpNameAccess.lexAll body | throwError "unsupported token"
  let some ss := RegExpNameAccess.parse ts | throwError "unsupported Unicode group access script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpNameScan.first a,RegExpNameScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpNameMatchSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut chunks : Array String := #[]
  let mut pending := ""
  let mut first := true
  for line in source.splitOn "\n" do
    if pending.endsWith ";" || pending.endsWith ";\r" then
      let splitNow : Bool := if chunks.isEmpty then
        match RegExpNameParts.scan true pending.utf8ByteSize pending with
        | some ts => match RegExpNameMatch.Parser.header ts with
          | some (_,[]) => true
          | _ => false
        | none => false
      else decide (pending.utf8ByteSize ≥ 310)
      if splitNow then
        chunks := chunks.push pending
        pending := ""
    pending := pending ++ (if first then "" else "\n") ++ line
    first := false
  chunks := chunks.push pending
  if chunks.size > 20 then throwError "too many match sections"
  let intro := chunks[0]?.getD ""
  let some ts := RegExpNameParts.scan true intro.utf8ByteSize intro |
    throwError "unsupported match declaration tokens"
  let some (d,[]) := RegExpNameMatch.Parser.header ts |
    throwError "unsupported match declarations"
  let head : RegExpNameParts.Slice := ⟨intro,intro.utf8ByteSize,ts⟩
  let some w := RegExpNameMatch.beginScript d | throwError "unsupported global bindings"
  let mut state := w
  let mut parts : Array RegExpNameParts.Block := #[]
  let mut spans := #[intro]
  for i in [1:20] do
    let s := chunks[i]?.getD ""
    let n := s.utf8ByteSize
    let some tokens := RegExpNameParts.scan false n s |
      throwError "unsupported match observation tokens"
    let some rows := RegExpNameMatch.rows d tokens.length tokens |
      throwError "unsupported match observation syntax"
    let some next := RegExpNameMatch.execute d.result rows state |
      throwError "failed match observation"
    let delta : RegExpNameParts.Delta := ⟨next.world.nodes.drop state.world.nodes.length,
      next.locals.take (next.locals.length - state.locals.length)⟩
    parts := parts.push ⟨⟨s,n,tokens⟩,rows,delta⟩
    spans := spans.push s
    state := next
  let links : Array (Nat × Nat) := #[(0,1),(3,4),(2,21),(20,22),(5,6),(8,9),(7,25),(24,26),(23,27),(10,11),(13,14),(12,30),(29,31),(15,16),(18,19),(17,34),(33,35),(32,36)]
  for (i,j) in links do
    spans := spans.push (spans[i]?.getD "" ++ spans[j]?.getD "")
  return Lean.toExpr (head,d,parts.toList,spans.toList.drop 20)
