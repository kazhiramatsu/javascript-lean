import Test262IntlGroupingRead
import Test262IntlExponentOutput

/-!
Observe successive bound calls on each formatter before the next assignment.
In particular, an empty list cannot discharge a nonempty schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlGrouping
open Values Objects


open Intl.Grouping
open IntlExponent (BoundGetter)

abbrev Step := Setting × Amount
def schedule (p : Place) (extended : Bool) :=
  (sequence extended).flatMap fun x => (calls p x).map (fun a => (x,a))

def run (p : Place) : List Step → List Text → Bool
  | [],[] => true
  | (x,a)::more,v::vs => decide (render p x a = some v) && run p more vs
  | _,_ => false

inductive Checked (p : Place) : List Step → List Text → Prop where
  | done : Checked p [] []
  | next : Received a → Formatted p x a v → Checked p rest tail →
      Checked p ((x,a)::rest) (v::tail)

theorem checked {p xs ys} (ok : run p xs ys = true) :
    Checked p xs ys ∧ ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨.done,rfl⟩
    | cons => cases ok
  | cons kv xs ih =>
    obtain ⟨x,a⟩ := kv
    cases ys with
    | nil => cases ok
    | cons v vs =>
      rw [run,Bool.and_eq_true,decide_eq_true_eq] at ok
      have rest := ih ok.2
      exact ⟨.next (received _) (formatted ok.1) rest.1,congrArg Nat.succ rest.2⟩

def verify (p : Program) := run p.loc (schedule p.loc p.extended) p.answers

structure Passed (p : Program) : Prop where
  assignments : (sequence p.extended).length = 3 ∧
    ∀ x ∈ sequence p.extended, Setup x ∧ BoundGetter
  resolved : Checked p.loc (schedule p.loc p.extended) p.answers
  assertions : p.answers.length = if p.loc = .german ∧ p.extended = false then 11 else 12

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify] at ok
  obtain ⟨ordered,size⟩ := checked ok
  refine ⟨⟨?_,fun x _ => ⟨setup x,Intl.Sign.captured⟩⟩,ordered,size.trans ?_⟩
  · cases p.extended <;> rfl
  · cases p.loc <;> cases p.extended <;> rfl

end JsProof.Test262.IntlGrouping
