import FlowClassZeroPrepare

/-! Resolve the symbol path and retain the actual outcome at the boundary between matching and assertions. -/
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

def program (p : Program) : Code Unit :=
  (entry p).bind fun c =>
  (install c).bind fun _ =>
  (RegExpMatch.AccessFlow.path (path c)).bind fun _ =>
    (matchPlan c p.subject).bind (observe p.expected)

def Trace (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) initial) (Flow.VM.start (.done ()) t)

theorem trace_iff : Trace p t ↔ ∃ c h u out,
    start p = (c,h) ∧ Prepared c h u ∧ RegExpMatch.Resolved u (path c) ∧
    Objects.RegExpMatches.Executed (ops c) u (.object c.id) (text p.subject) out ∧
    RegExpProtocol.Observed p.expected out t := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨c,h,made,tail⟩
    obtain ⟨_,u,built,rest⟩ := Runs.bind_iff.mp tail
    obtain ⟨_,_,lookup,body⟩ := Runs.bind_iff.mp rest
    obtain ⟨seen,rfl⟩ := (path_effect ..).run.mp lookup
    obtain ⟨out,w,ran,tested⟩ := Runs.bind_iff.mp body
    exact ⟨c,h,_,(out,w),entry_iff.mp made,prepared_iff.mp built,resolves.mp seen,
      matches_iff.mp ran,observe_iff.mp tested⟩
  rintro ⟨c,h,u,⟨out,w⟩,made,built,seen,ran,tested⟩
  exact ⟨c,h,entry_iff.mpr made,.bind (prepared_iff.mpr built)
    (.bind ((path_effect ..).run.mpr ⟨resolves.mpr seen,rfl⟩)
      (.bind (matches_iff.mpr ran) (observe_iff.mpr tested)))⟩

end JsProof.Test262.RegExpZero.ZeroFlow
