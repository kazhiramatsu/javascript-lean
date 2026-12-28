import ObjectPostTestLoop

/-! A bounded cursor exposes exactly the finite unrolling actually
witnessed by a successful computation. Erasing the bound recovers
the original post-test semantics. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.PostTest
variable {σ α : Type} {step : Step σ α} {R : σ → Action α → σ → Prop}

inductive Within (R : σ → Action α → σ → Prop) : Nat → σ → α → σ → Prop where
  | stop : R h (.exit a) t → Within R (n+1) h a t
  | next : R h .again u → Within R n u a t → Within R (n+1) h a t

theorem within_iff (spec : ∀ {h k t}, step h = some (k,t) ↔ R h k t) :
    run step n h = some (a,t) ↔ Within R n h a t := by
  constructor
  · intro hit
    induction n generalizing h with
    | zero => cases hit
    | succ n ih =>
      rw [run] at hit
      split at hit
      next => cases hit
      next eq => cases hit;exact .stop (spec.mp eq)
      next eq => exact .next (spec.mp eq) (ih hit)
  · intro ok
    induction ok with
    | stop hit => rw [run,spec.mpr hit]
    | next hit _ ih => rw [run,spec.mpr hit];exact ih

theorem erase (ok : Within R n h a t) : Ran R h a t := by
  induction ok with
  | stop hit => exact .stop hit
  | next hit _ ih => exact .next hit ih

theorem finite (ok : Ran R h a t) : ∃ m, ∀ n, m ≤ n → Within R n h a t := by
  induction ok with
  | stop hit =>
    refine ⟨1,?_⟩
    intro n ge
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 ge)
    | succ => exact .stop hit
  | next hit _ ih =>
    obtain ⟨m,stable⟩ := ih
    refine ⟨m+1,?_⟩
    intro n ge
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero m ge)
    | succ n => exact .next hit (stable n (Nat.le_of_succ_le_succ ge))

end JsProof.Objects.PostTest
