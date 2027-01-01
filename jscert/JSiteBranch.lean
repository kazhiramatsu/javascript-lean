import JSiteBase

/-!
The *same* condition controls both projections of a previous split.
The equalities carry each result only into its own branch. To obtain
cleanliness at the join we must prove both candidate terms clean.
-/
namespace JsProof.JSCert.Typed.Total.Site
set_option Elab.async false

theorem branchAnd {p a b c d : Prop} (h : choose p (a ∧ b) (c ∧ d)) :
    choose p a c ∧ choose p b d := by
  unfold choose at *
  split at h <;> rename_i hcond <;> simp only [hcond, ite_true, ite_false] <;> exact h

theorem branchValue {t : Ty} {p : Prop} {x y z : E t}
    (h : choose p (x = y) (x = z)) : x = choose p y z := by
  unfold choose at *
  split at h <;> rename_i hcond <;> simp only [hcond, ite_true, ite_false] <;> exact h

end JsProof.JSCert.Typed.Total.Site
