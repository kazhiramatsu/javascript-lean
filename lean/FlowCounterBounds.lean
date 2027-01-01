import FlowCounterCompose

/-!
On the exact binary64 natural-number interval the relational loop must
perform precisely limit minus start iterations. Outside that interval
the segment and trace correspondence does not require this lemma.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Flow.Counter
open Objects
open TopLevel (Env)
open Objects.CountedLoop (value Increment)
variable {S W A B : Type} {s t u : S} {a : A} {b : B}
  {e f d : Env} {strict : Bool} {k : Key} {i n m limit : Nat}

variable {op : Transition S}

theorem comparison (le : i ≤ limit) (small : limit ≤ 2^53) :
    CountedLoop.compare i limit = decide (i < limit) :=
  Values.Number.natural_lt (Nat.le_trans le small) small

theorem endpoint (run : Closed strict k limit op i n e s f t)
    (le : i ≤ limit) (small : limit ≤ 2^53) : i + n = limit := by
  obtain ⟨steps,last⟩ := run
  induction steps with
  | nil =>
    have stop := (test_iff.mp last).2.1
    rw [Nat.add_zero,comparison le small] at stop
    exact Nat.le_antisymm le (Nat.le_of_not_lt (of_decide_eq_false stop))
  | cons pre _ _ _ ih =>
    have go := (test_iff.mp pre).2.1
    rw [comparison le small] at go
    rw [Nat.add_succ,← Nat.succ_add] at last ⊢
    exact ih (of_decide_eq_true go) last

theorem length (run : Closed strict k limit op i n e s f t)
    (le : i ≤ limit) (small : limit ≤ 2^53) : n = limit - i := by
  rw [← endpoint run le small,Nat.add_sub_cancel_left]

theorem concrete_iff (le : i ≤ limit) (small : limit ≤ 2^53) :
    Closed strict k limit op i (limit-i) e s f t ↔ CountedLoop.Runs strict k limit op i e s f t := by
  refine ⟨closed_sound,?_⟩
  intro ran
  obtain ⟨count,steps⟩ := closed_iff.mpr ran
  rw [← length steps le small]
  exact steps

end JsProof.Flow.Counter
