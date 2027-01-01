import FlowModuleDeferredVisit
import FlowVisitSequence

/-!
The two source assertions bracket the operation. An invalid opening
assertion prevents all calls. The final assertion can fail without
erasing a visit that has already taken place.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredComposition
open ModuleDeferred (Cell Body Action Linked)
open Flow (Plan Runs)
open Flow.Effect (onSuccess)

open ModuleDeferred (Log initial Assertion)
open Flow (Visits)

abbrev Client := ModuleDeferred.Program

def checkLog (test : Assertion) : Program Log Runtime.Error Unit :=
  .read fun c => if test.agrees c.state then .done () else .blocked "unexpected log length"

def finish (p : Client) : ModuleDeferred.Result Unit → Program Log Runtime.Error Unit
  | .ok _ => checkLog p.input.final
  | .error _ => .blocked "uncaught operation"

def script (p : Client) : Program Log Runtime.Error Unit :=
  (checkLog p.input.initial).bind fun _ =>
    (operation p.dependency.linked p.input.dependency p.input.operation).bind (finish p)

variable {sys : System Log} {p : Client} {s t : Cell Log}

theorem check_iff {a : Assertion} :
    Runs sys (checkLog a) s () t ↔ a.agrees s.state = true ∧ s = t := by
  rw [checkLog,Flow.Runs.read_iff]
  cases a.agrees s.state with
  | true =>
    rw [ite_eq_left rfl,Flow.Runs.done_iff]
    exact ⟨fun h => ⟨rfl,h.2⟩,fun h => ⟨rfl,h.2⟩⟩
  | false =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h

theorem script_iff (impl : Handles sys p.dependency.linked.body) :
    Runs sys (script p) initial () t ↔
      p.input.initial.agrees initial.state = true ∧ p.run = (.ok (),t) ∧
        p.input.final.agrees t.state = true := by
  rw [script,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,rest⟩
    obtain ⟨ok,rfl⟩ := check_iff.mp first
    obtain ⟨v,u,run,done⟩ := Flow.Runs.bind_iff.mp rest
    cases v with
    | error => cases done
    | ok x =>
      obtain ⟨last,rfl⟩ := check_iff.mp done
      exact ⟨ok,(operation_iff impl _ _).mp run,last⟩
  · rintro ⟨first,run,last⟩
    exact ⟨(),initial,check_iff.mpr ⟨first,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨.ok (),t,(operation_iff impl _ _).mpr run,check_iff.mpr ⟨last,rfl⟩⟩⟩

theorem no_log_visit {a : Assertion}
    {e : Flow.Expansion (Cell Log) Unit (Outcome Runtime.Error)} :
    ¬ Visits e (checkLog a) s () t := by
  intro h
  cases h with
  | read step =>
    dsimp only at step
    cases h : a.agrees s.state <;> rw [h] at step <;> cases step

theorem called (e : Flow.Expansion (Cell Log) Unit (Outcome Runtime.Error)) :
    (∃ u, Visits e (script p) initial () u) ↔
      p.input.initial.agrees initial.state = true ∧ p.input.operation.triggers = true := by
  constructor
  · rintro ⟨u,hit⟩
    rcases Visits.bind_iff.mp hit with early|⟨_,_,first,later⟩
    · exact False.elim (no_log_visit early)
    obtain ⟨ok,rfl⟩ := check_iff.mp first
    rcases Visits.bind_iff.mp later with body|⟨result,s,_,late⟩
    · exact ⟨ok,(trigger_iff _ _ _ _).mp ⟨u,body⟩⟩
    cases result with
    | error => cases late
    | ok => exact False.elim (no_log_visit late)
  · rintro ⟨first,hit⟩
    refine ⟨initial,Visits.bind_iff.mpr (.inr
      ⟨(),initial,check_iff.mpr ⟨first,rfl⟩,Visits.bind_left ?_⟩)⟩
    exact requests _ _ _ _ hit

end JsProof.Test262.ModuleDeferredComposition
