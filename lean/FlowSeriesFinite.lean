import FlowSeries

/-! A list of instructions with a local evaluation budget. If each
successful instruction remains successful with more fuel, finitely many
per-instruction bounds can be replaced by one common bound. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Series.Finite

variable {W Q R C : Type}

def Trace (e : Expansion W Q R) (step : Nat → C → Plan W Q R Unit)
    (s : W) (xs : List C) (t : W) :=
  ∃ fuel, VM.Trace e (VM.start (compile (step fuel) xs) s) (VM.start (.done ()) t)

def Stable (e : Expansion W Q R) (step : Nat → C → Plan W Q R Unit) : Prop :=
  ∀ {m n : Nat} {x s t}, Runs (plain e) (step m x) s () t → m ≤ n →
    Runs (plain e) (step n x) s () t

variable {step : Nat → C → Plan W Q R Unit} {e : Expansion W Q R} {x : C}
  {xs ys : List C} {s t : W} {m n : Nat}

theorem nil : Trace e step s [] t ↔ s = t := by
  constructor
  · rintro ⟨_,run⟩; exact empty.mp (VM.execution_iff.mp run)
  · rintro rfl; exact ⟨0,VM.execution_iff.mpr .done⟩

theorem Stable.more (h : Stable e step)
    (run : Runs (plain e) (compile (step m) xs) s () t) (le : m ≤ n) :
    Runs (plain e) (compile (step n) xs) s () t := by
  induction xs generalizing s with
  | nil => exact run
  | cons x xs ih =>
    obtain ⟨u,head,rest⟩ := cons.mp run
    exact cons.mpr ⟨u,h head le,ih rest⟩

theorem Stable.cons (h : Stable e step) :
    Trace e step s (x :: xs) t ↔
      ∃ u, (∃ n, Runs (plain e) (step n x) s () u) ∧ Trace e step u xs t := by
  constructor
  · rintro ⟨fuel,run⟩
    obtain ⟨u,head,rest⟩ := Series.cons.mp (VM.execution_iff.mp run)
    exact ⟨u,⟨fuel,head⟩,fuel,VM.execution_iff.mpr rest⟩
  · rintro ⟨u,⟨m,head⟩,n,rest⟩
    exact ⟨max m n,VM.execution_iff.mpr (Series.cons.mpr
      ⟨u,h head (Nat.le_max_left _ _),h.more (VM.execution_iff.mp rest) (Nat.le_max_right _ _)⟩)⟩

theorem Stable.append (h : Stable e step) :
    Trace e step s (xs ++ ys) t ↔
      ∃ u, Trace e step s xs u ∧ Trace e step u ys t := by
  constructor
  · rintro ⟨n,run⟩
    obtain ⟨u,left,right⟩ := trace_append.mp run
    exact ⟨u,⟨n,left⟩,n,right⟩
  · rintro ⟨u,⟨m,left⟩,n,right⟩
    exact ⟨max m n,VM.execution_iff.mpr (Series.append.mpr
      ⟨u,h.more (VM.execution_iff.mp left) (Nat.le_max_left _ _),
        h.more (VM.execution_iff.mp right) (Nat.le_max_right _ _)⟩)⟩

end JsProof.Flow.Series.Finite
