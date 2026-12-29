import Test262MathSumIteratorNext

/-!
GetIterator and IteratorStepValue on a generator, a dense array and an array with its own iterator. The two generator executions have disjoint local heaps and use the same yield syntax. Each starts with a fresh record and its own accumulator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumIterator
open JsProof.Values JsProof.Objects
open Generator (Phase Located Resumed)
open MathSum (State Fold Rounded Summed box)

open Assignment.Closing (Hooks)
open Iteration (operations)
open Iteration.Indexed (Layout World start)

structure Program where
  plain : List Number
  first : Number
  yields : List Number
  second : Number
  seed : Number
  third : Number
  firstArg : Number
  unusedArg : Number
  deriving Repr, Lean.ToExpr

/-- Project the first argument from the evaluated argument list. Missing and
    nullish inputs are rejected before iterator acquisition. The Number wrapper
    makes the inherited lookup explicit. Neither its payload nor the surplus
    second argument participates in that lookup. -/
inductive Rejected (xs : List Number) : List Objects.Value → Memory → Prop
  | absent : Rejected xs [] base
  | numeric : Spread.acquire (operations (hooks xs 0) true 9 0) boxedNumber =
      .failed .method (some .typeError) boxedNumber →
      Rejected xs [box x,box y] boxedNumber
  | ordinary : Spread.acquire (operations (hooks xs 0) true 8 0) emptyObject =
      .failed .method (some .typeError) emptyObject →
      Rejected xs [.object 8] emptyObject

theorem invalid (p : Program) : Rejected p.yields [] base ∧
    Rejected p.yields [box p.firstArg,box p.unusedArg] boxedNumber ∧
    Rejected p.yields [.object 8] emptyObject :=
  ⟨.absent,.numeric (no_method _).2,.ordinary (no_method _).1⟩

def initial (h : Memory) (xs : List Number) := (generate h xs).2

theorem start_visits (id : ObjectId) (h : Memory) (ok : Summed xs y) :
    ∃ t, Visits id xs (initial h xs) 0 .minusZero xs t y :=
  visit id xs (.inl rfl) rfl ok.calls ok.rounded

def check (xs : List Number) (y : Number) : Bool :=
  decide (xs.length ≤ MathSum.limit) && (MathSum.sum xs).sameValue y

theorem check_iff : check xs y = true ↔ Summed xs y := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,Number.sameValue_iff,MathSum.summed_iff]

def approved (p : Program) := (decide (p.plain.length ≤ Arrays.maxLength) &&
  check p.plain p.first) && (check p.yields p.second && check p.yields p.third)

structure Runs (p : Program) : Prop where
  size : p.plain.length ≤ Arrays.maxLength
  literal : Summed p.plain p.first
  ordinary : Summed p.yields p.second
  own : Summed p.yields p.third
  directCall : acquired p.yields 8 8 (initial base p.yields) (initial base p.yields)
  firstTrace : ∃ t, Visits 8 p.yields (initial base p.yields) 0 .minusZero p.yields t p.second
  assignment : ∀ calls, Objects.Set calls (original p.seed) 8 iteratorKey (.object 3) (.object 8) 2
    (.normal true,overridden p.seed)
  indirectCall : acquired p.yields 9 8 (overridden p.seed) (initial (overridden p.seed) p.yields)
  secondTrace : ∃ t, Visits 9 p.yields (initial (overridden p.seed) p.yields) 0 .minusZero p.yields t p.third
  undefined : Rejected p.yields [] base
  number : Rejected p.yields [box p.firstArg,box p.unusedArg] boxedNumber
  object : Rejected p.yields [.object 8] emptyObject

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    check_iff,check_iff,check_iff]
  constructor
  · rintro ⟨⟨size,dense⟩,ordinary,own⟩
    obtain ⟨e₁,e₂,e₃⟩ := invalid p
    exact ⟨size,dense,ordinary,own,(direct _).2,start_visits _ _ ordinary,
      fun calls => (assigned _ calls).2.1,(custom _ _).2,start_visits _ _ own,e₁,e₂,e₃⟩
  · intro run; exact ⟨⟨run.size,run.literal⟩,run.ordinary,run.own⟩

theorem Runs.array (ok : Runs p) (layout : Layout) (h : Heap S) :
    let fresh := h.allocate (MathSum.array p.plain)
    h.node fresh.1 = none ∧ ∃ z,
      MathSum.Consume layout (start fresh.2 fresh.1 .value) 0 .minusZero p.plain z p.first ∧
      z.heap.node fresh.1 = some (MathSum.array p.plain) ∧ z.cursor.source = none :=
  ok.literal.literal ok.size layout h

theorem Runs.same (ok : Runs p) : p.second = p.third :=
  (MathSum.summed_iff.mp ok.ordinary).2.symm.trans (MathSum.summed_iff.mp ok.own).2

theorem Runs.preserved (ok : Runs p) :
    ∃ t, Visits 9 p.yields (initial (overridden p.seed) p.yields) 0 .minusZero p.yields t p.third ∧
      t.extra.phase = .completed ∧ t.extra.pending = [] ∧
      t.node 8 = some ((singleton p.seed).put iteratorKey (.fresh (.object 3))) := by
  obtain ⟨t,steps⟩ := ok.secondTrace
  exact ⟨t,steps,steps.completed.1,steps.completed.2,steps.preserve rfl⟩

end JsProof.Test262.MathSumIterator
