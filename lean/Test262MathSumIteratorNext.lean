import Test262MathSumIteratorAcquire

/-!
A normal generator step validates its receiver, resumes it, allocates a distinct result, observes done and only then reads a live value. Each live item advances the exact accumulator. Completion retains all preceding heap entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumIterator
open JsProof.Values JsProof.Objects
open Generator (Phase Located Resumed)
open MathSum (State Fold Rounded Summed box)

open Iteration (Moved advance done item)
variable {id : ObjectId}

theorem Emits.advance (out : Emits id h v finished xs j t) (original : List Number) :
    Iteration.advance (hooks original id) h id (.object 6) = (.ok j,t) := by
  have ahead : proceed h = enter (set h .executing h.extra.pending) := by
    unfold proceed
    cases out.before with
    | inl p => rw [p]
    | inr p => rw [p]
  have actual : Keyed.Constructor.call (hooks original id) h id [] (.object 6) = (.normal (.object j),t) := by
    change (if id = id then proceed h else (.typeError,h)) = _
    rw [ite_eq_left rfl,ahead,out.launches]
  rw [Iteration.advance,actual]

theorem Emits.done (out : Emits id h v finished xs j t) (original : List Number) :
    Iteration.done (hooks original id) t j = (.ok finished,t) := by
  have field := (out.doneRead (hooks original id).call).mono out.room
  rw [Iteration.done,Iteration.read,show Keyed.Constructor.doneKey = IteratorResult.doneKey from rfl,
    get_iff.mp field]
  rfl

theorem Emits.value (out : Emits id h v false xs j t) (original : List Number) :
    item (hooks original id) true t j = (.ok v,t) := by
  have field := (out.valueRead rfl (hooks original id).call).mono out.room
  change Iteration.read _ _ _ _ = _
  rw [Iteration.read,show Keyed.Constructor.valueKey = IteratorResult.valueKey from rfl,
    get_iff.mp field]
  rfl

inductive Visits (id : ObjectId) (initial : List Number) :
    Memory → Nat → State → List Number → Memory → Number → Prop
  | done : Emits id h .undef true [] j t →
      Moved (hooks initial id) true ⟨id,.object 6⟩ h (.exhausted,t) →
      MathSum.step k a .endOfInput = .complete y → Rounded a y →
      Visits id initial h k a [] t y
  | next : Emits id h (box x) false xs j t →
      Moved (hooks initial id) true ⟨id,.object 6⟩ h (.item (box x),t) →
      MathSum.step k a (.number x) = .advance (k+1) (MathSum.combine a (MathSum.part x)) →
      Visits id initial t (k+1) (MathSum.combine a (MathSum.part x)) xs u y →
      Visits id initial h k a (x::xs) u y

theorem visit (id : ObjectId) (initial : List Number) (readyNow : ready h)
    (remaining : h.extra.pending = xs) (steps : Fold k a xs n b) (value : Rounded b y) :
    ∃ u, Visits id initial h k a xs u y := by
  induction steps generalizing h with
  | nil =>
    obtain ⟨j,t,emit⟩ := exhausted id readyNow remaining
    exact ⟨t,.done emit (.complete (emit.advance initial) (emit.done initial))
      (congrArg _ (MathSum.finish_iff.mpr value)) value⟩
  | cons _ advance _ ih =>
    obtain ⟨j,t,emit⟩ := yield_one id readyNow remaining
    obtain ⟨u,rest⟩ := ih (h:=t) (.inr (by rw [emit.after]; rfl)) (by rw [emit.after]) value
    exact ⟨u,.next emit (.yielded (emit.advance initial) (emit.done initial)
      (emit.value initial)) advance rest⟩

theorem Visits.completed (run : Visits id initial h k a xs t y) :
    t.extra.phase = .completed ∧ t.extra.pending = [] := by
  induction run with
  | done emitted =>
    rw [emitted.after]
    exact ⟨rfl,rfl⟩
  | next _ _ _ _ ih => exact ih

theorem Visits.preserve (run : Visits id initial h k a xs t y) (present : h.node i = some o) :
    t.node i = some o := by
  induction run with
  | done emitted => exact emitted.keeps _ _ present
  | next emitted _ _ _ ih => exact ih (emitted.keeps _ _ present)

theorem Visits.returns (run : Visits id initial h k a xs t y) :
    y = MathSum.finish (MathSum.combine a (MathSum.total xs)) := by
  induction run with
  | done _ _ _ near => rw [MathSum.total,MathSum.combine_right]; exact (MathSum.finish_iff.mpr near).symm
  | next _ _ _ _ ih => rw [MathSum.total,← MathSum.combine_assoc]; exact ih

end JsProof.Test262.MathSumIterator
