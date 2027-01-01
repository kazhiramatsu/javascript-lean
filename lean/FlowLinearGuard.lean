import FlowLinearStore

/-! A decidable guard checks a precondition before any effects in its
continuation. Failure is blocked, distinct from a delivered exception. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear

variable {S A : Type}

def require (p : Prop) [Decidable p] (x : Code S A) : Code S A :=
  if p then x else .blocked "unmet precondition"

theorem require_eq (p : Prop) [Decidable p] (x : Code S A) (s : S) :
    effect (require p x) s = ((guard p : Option Unit) >>= fun _ => effect x s) := by
  rw [require,guard]
  by_cases h : p
  · rw [ite_eq_left h,ite_eq_left h]; rfl
  · rw [ite_eq_right h,ite_eq_right h]; rfl

theorem store_require (p : Prop) [Decidable p] (x : Code S Unit) (s : S) :
    store (require p x) s = ((guard p : Option Unit) >>= fun _ => store x s) := by
  rw [store,require_eq]
  cases (guard p : Option Unit) <;> rfl

theorem require_iff {p : Prop} [Decidable p] {x : Code S A} {s t : S} {a : A} :
    Runs machine (require p x) s a t ↔ p ∧ Runs machine x s a t := by
  rw [require]
  by_cases h : p
  · rw [ite_eq_left h]; exact ⟨fun r => ⟨h,r⟩,And.right⟩
  · rw [ite_eq_right h]; exact ⟨(fun r => by cases r),fun r => False.elim (h r.1)⟩

end JsProof.Flow.Linear
