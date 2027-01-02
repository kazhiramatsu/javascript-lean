import FlowLinearObservations
import FlowResizeZeroStep

/-! In addition to the linked byte witnesses, expose the complete
constructor log, with the observed result and post-getter heap for
every i, including the last zero request. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeZero
open TypedRABZero (Choice source which)
open TypedSpecies (Memory sourceBuffer resultId selection)
open TypedSpeciesComposition (fire dispatches)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e k : Element} {le own : Bool} {n i x : Nat} {c : Choice}
  {b t : Block} {h u : Bytes}
open Flow.Linear (isolate isolate_iff)
open Flow.Linear.Observations (Collected)
open TypedRABZero (change span moved)
open ResizeBound (natural)
open Objects.TypedArrays.Window (Transfer)

def issue (e k : Element) (c : Choice) (n i : Nat) :
    Code Unit (Objects.Completion Transfer × Memory) :=
  require (i ≤ n) <|
    (natural i).bind fun _ => (natural (n-i)).bind fun _ =>
      (ResizeStable.validate (source e n)).bind fun result =>
        match result with
        | .normal w =>
          (isolate IteratorSearch.start (Flow.TypedWindows.prepare (ResizeSpan.port (change i)) w
            (TypedRABSpan.request .slice n (.first .omitted)))).bind fun args =>
            match args.1 with
            | .normal cut =>
              require (cut.first = i ∧ cut.finish = n ∧ cut.automatic = false) <|
                (isolate c.home (invoke c e k n i)).bind fun out =>
                  (natural (i+1)).bind fun _ => .done out
            | _ => .blocked "unexpected conversion"
        | _ => .blocked "unavailable receiver"

def reply (e k : Element) (c : Choice) (n i : Nat) :=
  (Objects.Completion.normal (moved e k n i),c.after)

theorem issued (h : Step e k c le n i x b t) :
    Runs machine (issue e k c n i) () (reply e k c n i) () := by
  refine require_iff.mpr ⟨h.inside,Runs.bind_iff.mpr ⟨(),(),Flow.VM.execution_iff.mp h.number,
    Runs.bind_iff.mpr ⟨(),(),Flow.VM.execution_iff.mp h.difference.1,
      Runs.bind_iff.mpr ⟨_,(),Flow.VM.execution_iff.mp h.call.validated,?_⟩⟩⟩⟩
  refine Runs.bind_iff.mpr ⟨(.normal (span n i),IteratorSearch.update IteratorSearch.start),(),
    isolate_iff.mpr ⟨Flow.VM.execution_iff.mp h.call.startAt,rfl⟩,?_⟩
  exact require_iff.mpr ⟨⟨rfl,rfl,rfl⟩,Runs.bind_iff.mpr ⟨_,(),
    isolate_iff.mpr ⟨Flow.VM.execution_iff.mp h.call.invoked,rfl⟩,
    Runs.bind_iff.mpr ⟨(),(),Flow.VM.execution_iff.mp h.increment,.done⟩⟩⟩

theorem history (h : Walk e k c le n x i b t) :
    Collected (issue e k c n) (reply e k c n) (List.range' i (n+1-i)) := by
  induction h with
  | done gt =>
    rw [Nat.sub_eq_zero_of_le gt]
    exact Flow.Linear.Observations.nil
  | next step _ ih =>
    rw [Nat.succ_sub step.inside,List.range'_succ,Flow.Linear.Observations.cons]
    rw [Nat.succ_sub_succ_eq_sub] at ih
    exact ⟨issued step,ih⟩

end JsProof.Test262.ResizeZero
