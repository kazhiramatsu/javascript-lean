import Test262AsyncOptionalAwaitTotal

/-!
The arithmetic machine uses naturals. Under the source guard
every addition has exactly representable operands and sum, the loop
comparison agrees with binary64, and the final assertion compares
precisely the binary64 values of its arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalAwait
open GeneratorMeta (key num flag Store)
open AsyncEdge (Driver Op Total Drains Transition World)
open Values (Number)

def Safe (p : Program) : Prop :=
  p.limit ≤ 16 ∧ p.limit ≤ 2^53 ∧ p.expected ≤ 2^53 ∧ partialSum p.limit ≤ 2^53

instance (p : Program) : Decidable (Safe p) := by unfold Safe; infer_instance

theorem sum_bound {i n : Nat} (le : i ≤ n) : partialSum i ≤ partialSum n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

def units (n : Nat) := (Number.ofNat n).finiteUnits

theorem count_exact {p : Program} (safe : Safe p) {i : Nat} (lt : i < p.limit) :
    (Number.ofNat i).lt (Number.ofNat p.limit) = true ∧
    units (i + 1) = some (false, i*2^1074 + 2^1074) ∧
    units (partialSum i + i) = some (false,partialSum i*2^1074 + i*2^1074) := by
  have inc := Nat.le_trans lt safe.2.1
  have rhs := Nat.le_trans (sum_bound lt) safe.2.2.2
  refine ⟨(Number.natural_lt (Nat.le_trans (Nat.le_succ i) inc) safe.2.1).trans
    (decide_eq_true lt),?_,?_⟩
  · rw [units,Number.natural_exact inc,Nat.succ_mul]
  · rw [units,Number.natural_exact (n := partialSum i+i) rhs,Nat.add_mul]

theorem comparison_exact {p : Program} (safe : Safe p) :
    (driver p).Passes ↔ Number.ofNat p.expected = Number.ofNat (partialSum p.limit) := by
  rw [exact_answer]
  exact ⟨congrArg _,Number.natural_injective safe.2.2.1 safe.2.2.2⟩

theorem observations {p : Program} {s js t} (h : AsyncEdge.Execution (driver p) s js t) :
    js.length = p.limit + 2 ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
    t.data.compared = [(p.expected,partialSum p.limit)] ∧ t.data.reports = [[]] ∧
    t.data.heap = space p.limit ∧ t.data.count = partialSum p.limit := by
  have eq := (exact_answer p).mp ⟨s,js,t,h⟩
  obtain ⟨u,start,logs,v,runs,len,done,_⟩ := total p
  have same := Option.some.inj (start.symm.trans h.start)
  subst u
  obtain ⟨rfl,rfl⟩ := h.steps.deterministic runs
  refine ⟨len,h.steps.empty,h.accepted.2,?_,?_,?_,?_⟩
  · rw [done]; rfl
  · rw [done,final,asserted,ite_eq_left eq]; rfl
  · rw [done]; rfl
  · rw [done]; rfl

theorem failed {p : Program} (ne : p.expected ≠ partialSum p.limit) :
    ¬ (driver p).Passes ∧ ∃ t, (driver p).run (p.limit+2) = some t ∧
       t.data.compared = [(p.expected,partialSum p.limit)] ∧
       t.data.reports = [[.testError 0]] ∧ t.tasks.unhandled = [] := by
  obtain ⟨t,done,_,caught,run⟩ := (total p).exact
  refine ⟨fun h => ne ((exact_answer p).mp h),t,(run _).mpr (Nat.le_refl _),?_,?_,caught⟩
  · rw [done]; rfl
  · rw [done,final,asserted,ite_eq_right ne]; rfl

end JsProof.Test262.OptionalAwait
