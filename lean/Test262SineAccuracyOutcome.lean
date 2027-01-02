import Test262SineAccuracyTrial

/-!
The global declaration is a function, and only f, dx and x are referenced by the derivative body. The following classification concerns the callback arithmetic over all implementations, with no tolerance assumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SineAccuracy
open SineClosure (Approx Sample Computes delta calculate difference)
open Compound.BinaryArithmetic (product quotient)
open GeneratorMeta (unpack repack)
open Values (Number Text)
open GeneratorMeta (key hidden)

def global : Objects.Object :=
  {properties := [(key "derivative",.data (.object 7) true true false),hidden "Math" (.object 5) true]}

inductive Completion where
  | normal | test262Error

structure Outcome where
  sample : Trial
  status : Completion
  after : Objects.Object

def finish (t : Trial) : Outcome :=
  ⟨t, if fires t then .test262Error else .normal,global⟩

def run (i : Approx) (strict : Bool) := (trial i strict).map finish

def Condition (i : Approx) :=
  ∃ t, Trace i t ∧ (t.gap = .nan ∨ (absolute t.gap).rank < limit.rank)

theorem result {i strict t} (h : Trace i t) : run i strict = some (finish t) := by
  rw [run,trial_iff.mpr h]
  rfl

theorem registered (t : Trial) :
    (finish t).after.own (key "derivative") = some (.data (.object 7) true true false) ∧
    (finish t).after.own (key "Math") = some (.data (.object 5) true false true) :=
  ⟨rfl,rfl⟩

theorem normal_iff (i : Approx) (strict : Bool) :
    (∃ t, run i strict = some ⟨t,.normal,global⟩) ↔ Condition i := by
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨x,tr,_⟩ := total i
    rw [result tr] at ok
    refine ⟨x,tr,(safe_iff x).mp ?_⟩
    unfold finish at ok
    cases h : fires x with
    | false => rfl
    | true => rw [h] at ok; cases ok
  · rintro ⟨t,tr,h⟩
    refine ⟨t,?_⟩
    rw [result tr,finish,(safe_iff t).mpr h]
    rfl

theorem thrown_iff (i : Approx) (strict : Bool) :
    (∃ t, run i strict = some ⟨t,.test262Error,global⟩) ↔
      ∃ t, Trace i t ∧ t.gap ≠ .nan ∧ limit.rank ≤ (absolute t.gap).rank := by
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨x,tr,_⟩ := total i
    rw [result tr] at ok
    refine ⟨x,tr,(fires_iff x).mp ?_⟩
    unfold finish at ok
    cases h : fires x with
    | true => rfl
    | false => rw [h] at ok; cases ok
  · rintro ⟨t,tr,h⟩
    refine ⟨t,?_⟩
    rw [result tr,finish,(fires_iff t).mpr h]
    rfl

/-- Synthetic choices for checking the abstract boundary, without a claim
that a particular approximation must be provided by an engine. -/
def testFunction (answer : Number) : Approx :=
  fun x => if x = delta then answer else .posZero

def diagnostic (i : Approx) :=
  (trial i false).map fun t => (absolute t.gap,fires t)

end JsProof.Test262.SineAccuracy
