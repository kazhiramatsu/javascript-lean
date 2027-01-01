import FlowLinearQuery
import FlowSeries

/-! Assertion lists evaluate each side of a comparison separately. A
blocked left operand blocks the assertion before the right operand. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Query

variable {A B T : Type}

def compare (x : Op A) (y : Op B) (p : A → B → Bool) : Op Unit :=
  x.bind fun a => y.bind fun b => insist (p a b) (.done ())

theorem compare_iff (x : Op A) (y : Op B) (p : A → B → Bool) :
    eval (compare x y p) = some () ↔ (eval x).any fun a => (eval y).any (p a) := by
  rw [compare,bind]
  cases eval x with
  | none => constructor <;> intro h <;> cases h
  | some a =>
    dsimp only [Option.bind_eq_bind,Option.bind,Option.any]
    rw [bind]
    cases eval y with
    | none => constructor <;> intro h <;> cases h
    | some b =>
      dsimp only [Option.bind_eq_bind,Option.bind,Option.any]
      cases p a b with
      | false => constructor <;> intro h <;> cases h
      | true => exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem then_iff (p q : Op Unit) :
    eval (p.bind fun _ => q) = some () ↔ eval p = some () ∧ eval q = some () := by
  rw [bind]
  cases eval p with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some u => cases u; exact ⟨fun h => ⟨rfl,h⟩,And.right⟩

theorem require_iff (b : Bool) (x : Op Unit) :
    eval (insist b x) = some () ↔ b = true ∧ eval x = some () := by
  cases b with
  | false => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | true => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩

theorem every {code : T → Op Unit} {test : T → Bool}
    (law : ∀ t, eval (code t) = some () ↔ test t = true) (xs : List T) :
    eval (Series.compile code xs) = some () ↔ xs.all test = true := by
  induction xs with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons x xs ih => rw [Series.compile,then_iff,law,ih,List.all_cons,Bool.and_eq_true]

end JsProof.Flow.Linear.Query
