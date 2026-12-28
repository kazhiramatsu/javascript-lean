import ReplayBasis
import Test262RegExpSubclassCallbackReplay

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
    let mut marks : Array RegExpSubclassCallback.Phases.Mark := #[]
    for j in [:16] do
      let some a := RegExpSubclassCallback.Phases.beginStep strict program.thrown cursor (events.drop j) |
        throwError "failed callback preparation"
      let some c := RegExpSubclassCallback.Phases.prepareCall strict program.thrown a |
        throwError "failed callback method"
      let some d := RegExpSubclassCallback.Phases.gather strict program.thrown c |
        throwError "failed callback collection"
      let some b := RegExpSubclassCallback.Phases.render strict program.thrown d |
        throwError "failed callback invocation"
      let some next := RegExpSubclassCallback.Phases.endStep strict b |
        throwError "failed callback log observation"
      marks := marks.push ⟨RegExpSubclass.ForOf.Cuts.delta cursor a.1,a.2,
        RegExpSubclass.ForOf.Cuts.delta cursor c.1,c.2,
        RegExpSubclass.ForOf.Cuts.delta cursor d.1,d.2,
        RegExpSubclass.ForOf.Cuts.delta cursor b.1,b.2⟩
      deltas := deltas.push (RegExpSubclass.ForOf.Cuts.delta cursor next)
      cursor := next
    return (deltas.toList,marks.toList)
  let loose ← runMode false
  let strict ← runMode true
  return Lean.ShareCommon.shareCommon (Lean.toExpr (pieces.toList,program,loose,strict))
