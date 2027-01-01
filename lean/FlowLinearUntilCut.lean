import FlowLinearUntil

/-! A nonterminal prefix may be resumed at the precise saved store.
It never consumes or skips a terminal response. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Until

variable {S A : Type}

def advance (step : Code S (Option A)) : Nat → Code S Unit
  | 0 => .done ()
  | n+1 => step.bind fun
    | none => advance step n
    | some _ => .blocked "step past response"

def Cut (step : Code S (Option A)) (s : S) (n : Nat) (t : S) :=
  VM.Trace expansion (VM.start (advance step n) s) (VM.start (.done ()) t)

variable {step : Code S (Option A)} {s t u : S} {a : A} {n k : Nat}

theorem zero : Cut step s 0 t ↔ s = t := by
  rw [Cut,VM.execution_iff,advance,Runs.done_iff,and_iff_right rfl]

theorem succ : Cut step s (n+1) t ↔
    ∃ u, effect step s = some (none,u) ∧ Cut step u n t := by
  rw [Cut,VM.execution_iff,advance,Runs.bind_iff]
  constructor
  · rintro ⟨_|a,u,hit,more⟩
    · exact ⟨u,runs_iff.mp hit,VM.execution_iff.mpr more⟩
    · cases more
  · rintro ⟨u,hit,more⟩
    exact ⟨none,u,runs_iff.mpr hit,VM.execution_iff.mp more⟩

theorem Path.split (h : Path step s n a t) (earlier : k < n) :
    ∃ u, Cut step s k u ∧ Path step u (n-k) a t := by
  induction k generalizing n s with
  | zero => exact ⟨s,zero.mpr rfl,h⟩
  | succ k ih =>
    cases h with
    | stop => cases Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ earlier)
    | next hit tail =>
      obtain ⟨u,cut,later⟩ := ih tail (Nat.lt_of_succ_lt_succ earlier)
      exact ⟨u,succ.mpr ⟨_,hit,cut⟩,by rw [Nat.succ_sub_succ_eq_sub]; exact later⟩

theorem Cut.join (cut : Cut step s k u) (later : Path step u n a t) : Path step s (k+n) a t := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_add,zero.mp cut]
    exact later
  | succ k ih =>
    obtain ⟨_,hit,rest⟩ := succ.mp cut
    rw [Nat.succ_add]
    exact .next hit (ih rest)

theorem Cut.remaining (cut : Cut step s k u) (full : Path step s n a t) :
    k < n ∧ Path step u (n-k) a t := by
  induction k generalizing n s with
  | zero =>
    cases zero.mp cut
    refine ⟨?_,full⟩
    cases full <;> exact Nat.zero_lt_succ _
  | succ k ih =>
    obtain ⟨_,hit,rest⟩ := succ.mp cut
    cases full with
    | stop last => cases Option.some.inj (last.symm.trans hit)
    | next first tail =>
      cases Option.some.inj (first.symm.trans hit)
      obtain ⟨lt,path⟩ := ih rest tail
      exact ⟨Nat.succ_lt_succ lt,by rw [Nat.succ_sub_succ_eq_sub]; exact path⟩

end JsProof.Flow.Linear.Until
