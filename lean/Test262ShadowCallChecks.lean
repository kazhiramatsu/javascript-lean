import Test262ShadowCallClient

/-!
Separate the executable folded test list from the declarative call witnesses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCall
open JsProof.Values
open GlobalVisibility (ascii)

structure Program where
  kind : Text
  tests : List Test
  deriving Repr, Lean.ToExpr

instance (t : Test) : Decidable t.Expected := by
  cases t <;> unfold Test.Expected <;> infer_instance

def approved (ordinary : Bool) (p : Program) :=
  decide (ordinary = true ∧ p.kind = ascii "function" ∧ p.tests.isEmpty = false) &&
    p.tests.all (fun t => decide t.Expected)

inductive Performed : List Test → Prop where
  | nil : Performed []
  | cons : t.Expected → t.executes → Performed ts → Performed (t::ts)

theorem performed_iff (ts : List Test) :
    ts.all (fun t => decide t.Expected) = true ↔ Performed ts := by
  induction ts with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq,ih]
    exact ⟨fun ⟨h,r⟩ => .cons h (Test.realized h) r,fun s => by
      cases s with | cons h _ r => exact ⟨h,r⟩⟩

def Observed (ordinary : Bool) (p : Program) :=
  (ordinary = true ∧ p.kind = ascii "function" ∧ p.tests.isEmpty = false) ∧
  ShadowBase.Born ShadowBase.realm ShadowBase.fresh ShadowBase.initial ∧
  ShadowEval.Identifies false .typeError ∧ Performed p.tests

theorem approved_iff : approved ordinary p = true ↔ Observed ordinary p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,performed_iff]
  exact ⟨fun h => ⟨h.1,ShadowBase.created _,ShadowEval.identifies _ _,h.2⟩,
    fun h => ⟨h.1,h.2.2.2⟩⟩

end JsProof.Test262.ShadowCall
