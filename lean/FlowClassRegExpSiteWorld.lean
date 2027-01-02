import FlowClassRegExpSiteRun

/-! Set up and run a direct matchAll call before transferring control to the observer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatch.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open RegExpMatchAll (Result)
open StringFlags (Realm)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
variable {A : Type} {s : Site A} {r : Realm} {h t : World}
  {call : Handler A} {eval : Callback A} {v : V}

def scriptPlan (make : Plan (Site A)) (call : Handler A) (eval : Callback A)
    (v : V) (see : Observe A) : Plan Unit :=
  make.bind fun s => heapCell.embed (after s call eval v see)

def Returned (make : Plan (Site A)) (call : Handler A) (eval : Callback A)
    (v : V) (see : Observe A) (t : World) :=
  ∃ r, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan make call eval v see) initial) (Flow.VM.start (.done ()) r) ∧
    r.heap = t

theorem returned_iff {make choice} (ready : SetsUp make choice)
    (ok : Handles call eval) {see : Observe A} :
    Returned make call eval v see t ↔ ∃ s q h, choice = some s ∧
      s.Executed eval v (.normal q,h) ∧ Runs machine (see s q) h () t := by
  constructor
  · rintro ⟨r,trace,rfl⟩
    obtain ⟨s,_,seen,later⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨made,rfl⟩ := ready.mp seen
    obtain ⟨u,run,rfl⟩ := heapCell.frame.mp later
    obtain ⟨q,h,ran,rest⟩ := (after_iff ok).mp run
    exact ⟨s,q,h,made,ran,rest⟩
  rintro ⟨s,q,h,made,ran,rest⟩
  exact ⟨{s.realm with heap := t},Flow.VM.execution_iff.mpr
    (.bind (ready.mpr ⟨made,rfl⟩)
      (heapCell.frame.mpr ⟨t,(after_iff ok).mpr ⟨q,h,ran,rest⟩,rfl⟩)),rfl⟩

theorem executed_iff {out} : s.Executed eval v out ↔ s.execute eval v = some out := by
  refine ⟨?_,Site.executed⟩
  rintro ⟨path,ran⟩
  rw [Site.execute,ite_eq_left (RegExpMatch.AccessFlow.resolves.mpr path)]
  exact RegExpMatchAll.run_iff.mpr ran

end JsProof.Test262.RegExpMatch.SpeciesFlow
