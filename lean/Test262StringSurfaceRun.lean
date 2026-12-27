import Test262StringSurfaceStep

/-! One heap across all actions. A property-helper script must use a
helper instruction. A default-harness script cannot contain one. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringSurface
open Objects
open StringScripts (World)

abbrev Program := List Action

def execute (h : World) : Program → Option World
  | [] => some h
  | x :: xs => (step h x).bind fun t => execute t xs

inductive Runs : World → Program → World → Prop where
  | done : Runs h [] h
  | cons : Step h x t → Runs t xs u → Runs h (x :: xs) u

theorem ran (ok : execute h xs = some t) : Runs h xs t := by
  induction xs generalizing h with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped hit) (ih rest)

def Valid (helper : Bool) (p : Program) :=
  p.any Action.helper = helper ∧ p.any Action.observation = true ∧ ∃ h, Runs StringCreation.initial p h

def checkAs (helper : Bool) (p : Program) :=
  decide (p.any Action.helper = helper) && p.any Action.observation &&
    (execute StringCreation.initial p).isSome

theorem valid (ok : checkAs helper p = true) : Valid helper p := by
  rw [checkAs,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  cases run : execute StringCreation.initial p with
  | none => rw [run] at ok;cases ok.2
  | some t => exact ⟨t,ran run⟩

theorem excludes (proof : Valid helper p) : ¬ Valid (!helper) p := by
  intro other
  have conflict := proof.1.symm.trans other.1
  cases helper <;> cases conflict

end JsProof.Test262.StringSurface
