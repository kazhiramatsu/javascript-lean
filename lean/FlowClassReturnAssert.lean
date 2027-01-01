import FlowClassReturnOperand
import FlowSeries

/-! Evaluate both assertion operands before comparing them. Every accepted
    assertion contributes a SameValue event to the history. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def assertion (a : Derived.Assertion) : Task Unit :=
  (operand a.lhs).bind fun x =>
  (operand a.rhs).bind fun y => compare x y

variable {s t : State} {a : Derived.Assertion} {xs : List Derived.Assertion}

theorem assertion_iff :
    Runs machine (assertion a) s () t ↔
      ∃ v, a.lhs.eval s = some v ∧ a.rhs.eval s = some v ∧ t = s.note (.same v v) := by
  rw [assertion,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,one,rest⟩
    obtain ⟨left,rfl⟩ := (operand_iff _).mp one
    obtain ⟨_,_,two,endCheck⟩ := Runs.bind_iff.mp rest
    obtain ⟨right,rfl⟩ := (operand_iff _).mp two
    obtain ⟨rfl,last⟩ := State.compared (compare_iff.mp endCheck)
    exact ⟨_,left,right,last⟩
  · rintro ⟨v,left,right,rfl⟩
    refine ⟨v,s,(operand_iff _).mpr ⟨left,rfl⟩, Runs.bind_iff.mpr
      ⟨v,s,(operand_iff _).mpr ⟨right,rfl⟩,compare_iff.mpr ?_⟩⟩
    rw [State.compare,ite_eq_left ((Properties.same_iff v v).mpr rfl)]

def assertions := Flow.Series.compile assertion

theorem assertions_iff : Runs machine (assertions xs) s () t ↔ Derived.Verified s xs t := by
  constructor
  · induction xs generalizing s with
    | nil => intro run; cases run; exact .done
    | cons a xs ih =>
      intro run
      obtain ⟨_,one,more⟩ := Flow.Series.cons.mp run
      obtain ⟨_,left,right,rfl⟩ := assertion_iff.mp one
      exact .next left right (ih more)
  · intro ok
    induction ok with
    | done => exact .done
    | next left right _ ih =>
      exact Flow.Series.cons.mpr ⟨_,assertion_iff.mpr ⟨_,left,right,rfl⟩,ih⟩

theorem retained (ok : Runs machine (assertions xs) s () t) :
    t.env = s.env ∧ t.self = s.self :=
  (assertions_iff.mp ok).effects

end JsProof.Test262.Classes.ReturnFlow
