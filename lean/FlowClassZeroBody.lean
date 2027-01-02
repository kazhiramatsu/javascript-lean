import FlowClassZeroCommit
import FlowClassRegExpSplitApply

/-! Declaration order determines the two fresh identities. Both branches keep the actual receiver and the callback bound to that object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpZero.ZeroFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpClosures (localVar write Reply unsupported)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpIterator (functionPrototype)
open RegExpExec (zeroKey lastKey execKey)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringMatchIterator (builtinExec)
variable {h t : World} {s : Text} {c : Context} {p : Program}
  {i : ObjectId} {e : Effect} {v : V}
open RegExpArray.ArrayFlow (create create_effect)
open RegExpProtocol.ProtocolFlow (observe observe_iff inspected)

def entry (p : Program) : Code Context :=
  if p.separate then
    (allocate (proto functionPrototype)).bind fun fn =>
    (create p.source).bind fun r => .done ⟨r.id,fn,p.source,p.plan⟩
  else
    (create p.source).bind fun r =>
    (allocate (proto functionPrototype)).bind fun fn => .done ⟨r.id,fn,p.source,p.plan⟩

theorem entry_effect (p) : effect (entry p) initial = some (start p) := by
  rw [entry,start]
  cases p.separate <;> rfl

theorem entry_iff : Runs machine (entry p) initial c h ↔ start p = (c,h) := by
  rw [Flow.Linear.runs_iff,entry_effect,Option.some.injEq]

theorem fresh (ok : Runs machine (entry p) initial c h) :
    c.fn ≠ builtinExec ∧ c.fn ≠ c.id ∧
    h.node c.fn = some (proto functionPrototype) ∧ h.node c.id = some StringFlags.literal := by
  have ids := distinct p
  rw [entry_iff.mp ok] at ids
  exact ids

end JsProof.Test262.RegExpZero.ZeroFlow
