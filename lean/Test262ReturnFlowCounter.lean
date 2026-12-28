import Test262ReturnFlowCall
import Test262LabelBreakStep
import Test262GeneratorMetaEval

/-!
Each function increments its own global before return. The multiplier is present in the AST but cannot run. A second return cannot win over a preceding bare return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReturnFlow
open GeneratorMeta (V num strict key fn functionProto)
open TryFlow (Action)
open BlockAbrupt (follow)
open Values (Number)

inductive Form where
  | bare
  | current
  | twice
  deriving Lean.ToExpr

def Form.result (f : Form) (n : Nat) : V :=
  match f with
  | .current => num (n+1)
  | _ => .undef

def update : Action Nat V := fun n =>
  if n+1 ≤ 2^53 then some (.normal (some (num n)),n+1) else none

def read : Action Nat V := fun n => some (.returned (num n),n)

def times (factor : Nat) : Action Nat V := fun n =>
  if n*factor ≤ 2^53 then some (.normal (some (num (n*factor))),n*factor)
  else none

def exit (f : Form) : Action Nat V :=
  match f with
  | .bare => leave .undef
  | .current => read
  | .twice => follow (leave .undef) read

def counter (f : Form) (factor : Nat) : Action Nat V :=
  follow update (follow (exit f) (times factor))

theorem exact_update {n : Nat} (ok : n+1 ≤ 2^53) :
    update n = some (.normal (some (num n)),n+1) ∧
    (Number.ofNat (n+1)).finiteUnits = some (false,n*2^1074 + 1*2^1074) :=
  ⟨ite_eq_left ok,(LabelBreak.add_units ok).2.2⟩

theorem leave_now (f : Form) (n : Nat) :
    exit f (n+1) = some (.returned (f.result n),n+1) := by
  cases f <;> rfl

theorem counter_return {n} (ok : n+1 ≤ 2^53) (f : Form) (factor : Nat) :
    counter f factor n = some (.returned (f.result n),n+1) :=
  BlockAbrupt.follow_iff.mpr (.more (q := .returned (f.result n))
    (exact_update ok).1 (BlockAbrupt.returned (leave_now f n) _))

theorem counter_called {n} (ok : n+1 ≤ 2^53) (f : Form) (factor : Nat) :
    Invocation .undef (counter f factor) n (.ok (f.result n)) (n+1) :=
  returns (counter_return ok f factor) _

structure Spec where
  start : Nat
  factor : Nat
  deriving Lean.ToExpr

structure Counters where
  first : Spec
  expected1 : Nat
  second : Spec
  expected2 : Nat
  third : Spec
  deriving Lean.ToExpr

def Spec.safe (spec : Spec) := decide (spec.start+1 ≤ 2^53)

def checkCounters (c : Counters) :=
  c.first.safe && c.second.safe && c.third.safe &&
  strict (num (c.first.start+1)) (num c.expected1) &&
  strict (num (c.second.start+1)) (num c.expected2) &&
  strict (Form.twice.result c.third.start) .undef

structure CountersDone (c : Counters) : Prop where
  valid : c.first.safe = true ∧ c.second.safe = true ∧ c.third.safe = true
  first : Invocation .undef (counter .bare c.first.factor) c.first.start (.ok .undef) (c.first.start+1)
  second : Invocation .undef (counter .current c.second.factor) c.second.start
    (.ok (num (c.second.start+1))) (c.second.start+1)
  third : Invocation .undef (counter .twice c.third.factor) c.third.start (.ok .undef) (c.third.start+1)
  actual1 : strict (num (c.first.start+1)) (num c.expected1) = true
  actual2 : strict (num (c.second.start+1)) (num c.expected2) = true

theorem checkCounters_iff {c} : checkCounters c = true ↔ CountersDone c := by
  simp only [checkCounters,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨one,two⟩,three⟩,first⟩,second⟩,_⟩
    exact ⟨⟨one,two,three⟩,counter_called (of_decide_eq_true one) .bare _,
      counter_called (of_decide_eq_true two) .current _,counter_called (of_decide_eq_true three) .twice _,
      first,second⟩
  · intro h
    obtain ⟨one,two,three⟩ := h.valid
    exact ⟨⟨⟨⟨⟨one,two⟩,three⟩,h.actual1⟩,h.actual2⟩,rfl⟩

end JsProof.Test262.ReturnFlow
