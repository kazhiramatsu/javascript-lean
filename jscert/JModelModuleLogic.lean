import JModelPipeline

/-!
Local congruence rules for module observations and the option-valued
transitions that implement them. Rewriting uses witnesses directly, so
neither a relation nor a transition needs equality of functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleLogic

theorem witness {α : Sort u} {p q : α → Prop} (h : ∀ a, p a = q a) :
    (∃ a, p a) = (∃ a, q a) :=
  propext (exists_congr (fun a => (h a).to_iff))

variable {α β γ : Type}

theorem next {x y : Option α} {f g : α → Option β} (h : x = y)
    (step : ∀ a, f a = g a) :
    x.bind f = y.bind g := by
  cases h
  cases x with
  | none => rfl
  | some a => exact step a

theorem transition {x y : Option α} {f g : α → Option β} (h : x = y)
    (step : ∀ a, f a = g a) :
    (x >>= f) = (y >>= g) := next h step

theorem assoc (x : Option α) (f : α → Option β) (g : β → Option γ) :
    (x >>= f) >>= g = x >>= fun a => f a >>= g := by
  cases x <;> rfl

theorem finish (x : Option α) : (x >>= pure) = x := by
  cases x <;> rfl

theorem every {xs : List α} {f : α → Bool} (h : ∀ x ∈ xs, f x = true) :
    xs.all f = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,h x (.head _),ih (fun y m => h y (.tail _ m))]
    rfl

theorem ordinal {i n : Nat} (h : i < n) : i ∈ List.range n := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [List.range_succ]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl eq => exact List.mem_append_right _ (List.mem_singleton.mpr eq)
    | inr lt => exact List.mem_append_left _ (ih lt)

end JsProof.JSCert.Registered.ModuleLogic
