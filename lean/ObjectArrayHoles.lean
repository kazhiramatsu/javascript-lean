import ObjectArrayCallbackTrace

/-!
A trace consisting entirely of property misses reaches the ordinary
endpoint. No callback can be responsible for its completion. An empty
fold without an initial value fails there, while an existing undefined
property can supply an accumulator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback.Holes
open Values

variable {S : Type} {q : Loop S} {h : Heap S} {s : Progress} {p : Nat}
  {step : Tick S} {out : Trail S}

def absent (ev : Event) :=
  match ev.slot with
  | .normal none => true
  | _ => false

theorem pass (ran : q.tick h s p = some step) (miss : absent step.event = true) :
    step.event.call = none ∧ nextStep step.result = .advance s := by
  obtain ⟨⟨status,t⟩,_,applied,ev⟩ := tick_iff.mp ran
  rw [ev] at miss ⊢
  cases status with
  | normal slot =>
    cases slot with
    | some => cases miss
    | none =>
      rw [(hole q t s _).1] at applied
      rw [← (Prod.mk.inj (Option.some.inj applied)).1]
      exact ⟨rfl,rfl⟩
  | _ => cases miss

theorem untouched (ran : Visits q h s p out) (miss : out.events.all absent = true) :
    out.result = q.finish s ∧ ∀ ev ∈ out.events, ev.call = none := by
  induction ran with
  | done => exact ⟨rfl,fun _ hx => by cases hx⟩
  | stop _ tick stop =>
    rw [List.all_cons,Bool.and_eq_true] at miss
    obtain ⟨_,step⟩ := pass tick miss.1
    rw [step] at stop
    cases stop
  | more _ tick adv _ ih =>
    rw [Trail.prepend,List.all_cons,Bool.and_eq_true] at miss
    obtain ⟨no,step⟩ := pass tick miss.1
    rw [step] at adv
    cases adv
    obtain ⟨finish,tail⟩ := ih miss.2
    refine ⟨finish,?_⟩
    intro ev hx
    cases hx with
    | head => exact no
    | tail _ there => exact tail ev there

theorem unseeded (ran : Visits q h q.begin 0 out) (miss : out.events.all absent = true)
    (fold : q.method.folds = true) (missing : q.request.extra = none) :
    out.result = .typeError ∧ ∀ ev ∈ out.events, ev.call = none := by
  obtain ⟨result,never⟩ := untouched ran miss
  rw [fold_empty fold,missing] at result
  exact ⟨result,never⟩

theorem present_undefined (fold : q.method.folds = true) (missing : s.accumulator = none)
    (k : Nat) :
    q.applySlot s k (.normal (some .undef),h) =
      some (.normal (.more {s with accumulator := some .undef}),h) ∧
    q.plan s k (.normal (some .undef)) = none := by
  refine ⟨seed fold missing,?_⟩
  change q.callFor s k .undef = none
  rw [Loop.callFor,fold,missing]
  rfl

end JsProof.Objects.ArrayCallback.Holes
