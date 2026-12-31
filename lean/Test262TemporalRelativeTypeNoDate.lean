import Test262TemporalRelativeTypeInstance

/-!
Undefined is a successful relativeTo lookup. Continue reading options to unit for total, or through smallestUnit for round. For the latter the omitted increment and smallest unit are valid together. Only the subsequent calendar-unit check fails.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeType
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Call)
open TemporalRelativeCalendar (Scope Other)
open TemporalWrong (Make Sample Row)
open GeneratorMeta (V key ascii)
open RelativeType (requiresDate nonzero calendar largest)
open TemporalRound (Point Held)
open Options (Measure)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V} {d : Duration}

def allowed (a : Action) (d : Duration) :=
  a.checked && decide (a.method ≠ .compare) && (Options.unitName a.unit).any (requiresDate d)

structure Needs (a : Action) (d : Duration) : Prop where
  options : a.checked = true
  member : a.method ≠ .compare
  request : ∃ u, Options.unitName a.unit = some u ∧
    (calendar (largest d) = true ∨ calendar u = true) ∧ (nonzero d ∨ calendar u = true)

theorem needs (ok : allowed a d = true) : Needs a d := by
  rw [allowed,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨good,member⟩,control⟩ := ok
  refine ⟨good,member,?_⟩
  cases hit : Options.unitName a.unit <;> rw [hit] at control
  · cases control
  · exact ⟨_,rfl,Bool.or_eq_true _ _ |>.mp control,(RelativeType.needs _ _).mp control⟩

open TemporalPrecision (Seen)

inductive Remainder (w : World S) (id : ObjectId) (a : Action) : Prop where
  | total : a.method = .total → Seen w id (a.options .undef) .unit →
      (a.options .undef).lookup .unit = .primitive (.text a.unit) → Remainder w id a
  | round : a.method = .round →
      Seen w id (a.options .undef) .roundingIncrement →
      (a.options .undef).lookup .roundingIncrement = .undef →
      Seen w id (a.options .undef) .roundingMode →
      (a.options .undef).lookup .roundingMode = .undef →
      Seen w id (a.options .undef) .smallestUnit →
      (a.options .undef).lookup .smallestUnit = .undef →
      Observed.allowed false 1 1000 = true →
      (∀ u, Observed.rank u ≤ Observed.rank .nanosecond) → Remainder w id a

structure Defaulted (w : World S) (id : ObjectId) (a : Action) (d : Duration) : Prop where
  previous : TemporalRelativeReject.Earlier w id a .undef
  relative : Seen w id (a.options .undef) .relativeTo
  anchor : (a.options .undef).lookup .relativeTo = .undef
  read : Remainder w id a
  reject : Needs a d

theorem defaulted (h : Context r e fn a d i w) (ok : Needs a d)
    (node : w.heap.node k = some ((a.options .undef).object r fn)) : Defaulted w k a d := by
  have links := TemporalRelativeShape.access h.scope.initial.home ok.options node
  have seen := TemporalPrecision.visible h.scope.initial.home.clean node
  refine ⟨links.previous,links.relative,links.value,?_,ok⟩
  cases hm : a.method with
  | compare => exact False.elim (ok.member hm)
  | total => exact .total hm (seen _) (by rw [Action.options,hm];rfl)
  | round =>
    exact .round hm (seen _) (by rw [Action.options,hm];rfl) (seen _)
      (by rw [Action.options,hm];rfl) (seen _) (by rw [Action.options,hm];rfl)
      (by decide) (fun u => by cases u <;> decide)

end JsProof.Test262.TemporalRelativeType
