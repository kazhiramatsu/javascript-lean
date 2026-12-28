import ReplayBasis
import Test262RegExpSubclassCallback

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpSubclassCallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut chunks : Array String := #[]
  let mut pending := ""
  let mut first := true
  for line in body.splitOn "\n" do
    if pending.utf8ByteSize >= 340 && [";",",","}"].any (fun k => pending.endsWith k || pending.endsWith (k ++ "\r")) then
      chunks := chunks.push pending
      pending := ""
    pending := pending ++ (if first then "" else "\n") ++ line
    first := false
  chunks := chunks.push pending
  if chunks.size > 16 then throwError "too many subclass segments"
  let mut offset := 0
  let mut pieces : Array RegExpSubclass.Slices.Slice := #[]
  for i in [:16] do
    let s := chunks[i]?.getD ""
    let width := s.utf8ByteSize
    let some ts := RegExpSubclass.Slices.scanAt offset width s |
      throwError "unsupported RegExp subclass token"
    pieces := pieces.push ⟨s,offset,width,ts⟩
    offset := offset + width
  let some program := RegExpSubclassCallback.parse (RegExpSubclass.Slices.tokens pieces.toList) |
    throwError "unsupported RegExp subclass script"
  let events := RegExpSubclassCallback.plan program
  if events.length > 16 then throwError "too many subclass callback steps"
  let runMode (strict : Bool) := do
    let mut cursor := RegExpSubclassCallback.initial
    let mut deltas : Array RegExpSubclass.ForOf.Cuts.Delta := #[]
    for j in [:16] do
      let actions := (events.drop j).take 1
      let some next := RegExpSubclass.ForOf.run (RegExpSubclassCallback.call strict program.thrown) cursor actions |
        throwError "failed callback log observation"
      deltas := deltas.push (RegExpSubclass.ForOf.Cuts.delta cursor next)
      cursor := next
    return deltas.toList
  let loose ← runMode false
  let strict ← runMode true
  return Lean.toExpr (pieces.toList,program,loose,strict)
