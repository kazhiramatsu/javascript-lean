import ObjectTypedTransferRun

/-!
Soundness, deterministic outcomes and sufficient evaluator fuel for
every finite trace. The public set operations use phase information
to distinguish JS errors of the same class.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Transfer
open Values

variable {S : Type}

variable {ops : Ops S} {ctx : Context} {h t : Heap S} {p q : Frame} {out : End S} {n : Nat}

theorem sound (ok : run ctx ops n h p = some out) : Runs ctx ops h p out := by
  induction n generalizing h p with
  | zero => cases ok
  | succ _ ih =>
    rw [run] at ok
    cases done : stopped p with
    | some status => cases p <;> cases done;cases ok;exact .stop
    | none =>
      rw [done] at ok
      obtain ⟨⟨_,_⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
      exact .next (tick_iff.mp one) (ih rest)

theorem Runs.complete (steps : Runs ctx ops h p out) :
    ∃ min, ∀ n, min ≤ n → run ctx ops n h p = some out := by
  induction steps with
  | stop =>
    refine ⟨1,?_⟩
    intro n bound
    cases n with
    | zero => cases bound
    | succ => rfl
  | @next h p t q out one _ ih =>
    obtain ⟨min,done⟩ := ih
    refine ⟨min+1,?_⟩
    intro n bound
    cases n with
    | zero => cases bound
    | succ n =>
      have live : stopped p = none := by cases p <;> first | rfl | cases one
      rw [run,live]
      exact Assign.bind_some_iff.mpr ⟨_,tick_iff.mpr one,done n (Nat.le_of_succ_le_succ bound)⟩

theorem Runs.unique {other : End S} (a : Runs ctx ops h p out) (b : Runs ctx ops h p other) :
    out = other := by
  obtain ⟨n,left⟩ := a.complete
  obtain ⟨m,right⟩ := b.complete
  exact Option.some.inj ((left (n+m) (Nat.le_add_right _ _)).symm.trans
    (right (n+m) (Nat.le_add_left _ _)))

end JsProof.Objects.TypedArrays.Transfer
