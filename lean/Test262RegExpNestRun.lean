import Test262RegExpNestRegisters

/-! The accepting equality is independent of the parsing branch.
Each branch permits either expected initializer. A wrong length has
an explicit pair of incompatible observations on the two arrays. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNest
open Objects
open Values (Text Number)
open Objects.RegExpNest (captures)
open StringScripts (World)
open RegExpSweep (num)

structure Program where
  names : Names
  subject : Text
  depth : Nat
  capturing : Bool
  pushes : Bool
  deriving Lean.ToExpr

def Program.actualCount (p : Program) := captures p.capturing p.depth
def Program.expectedCount (p : Program) := captures p.pushes p.depth

def supported (p : Program) :=
  p.names.ready && Strings.allowed p.subject && p.subject.all Strings.WordPattern.word &&
    decide (p.subject.length ≤ 1024 ∧ p.depth ≤ 512)

theorem valid (ok : supported p = true) : Instantiated p.names ∧ Valid p.subject p.depth := by
  obtain ⟨abc,size⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ab,letters⟩ := Bool.and_eq_true_iff.mp abc
  obtain ⟨names,text⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨width,depth⟩ := of_decide_eq_true size
  exact ⟨instantiated names,text,letters,width,depth⟩

def check (p : Program) := supported p && decide (p.actualCount = p.expectedCount)

structure Ran (p : Program) (j : ObjectId) (h : World) : Prop where
  bindings : Instantiated p.names
  generated : Built p.subject p.capturing p.depth initial
  construction : Constructed p.subject p.capturing p.depth
  execution : Executed p.subject p.capturing p.depth
  expected : Expected p.subject p.depth p.actualCount p.pushes j h
  arrays : ArraysMatch p.subject (p.actualCount+1) (p.expectedCount+1) j h

theorem ran (ok : supported p = true) : ∃ j h, Ran p j h := by
  obtain ⟨vars,inputs⟩ := valid ok
  obtain ⟨j,h,built,views⟩ := realize inputs p.capturing p.pushes
  exact ⟨j,h,vars,inputs.built ..,constructed inputs _,executed inputs _,built,views⟩

def Verified (p : Program) :=
  ∃ j h, Ran p j h ∧ Compared h j p.subject (p.actualCount+1)

theorem safe (ok : supported p = true) :
    p.actualCount+1 ≤ 2^53 ∧ p.expectedCount+1 ≤ 2^53 :=
  ⟨Nat.le_trans ((valid ok).2.slots p.capturing) (by decide),
    Nat.le_trans ((valid ok).2.slots p.pushes) (by decide)⟩

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨allowed,counts⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨j,h,steps⟩ := ran allowed
  have arrays := steps.arrays
  rw [← of_decide_eq_true counts] at arrays
  exact ⟨j,h,steps,arrays.same (safe allowed).1⟩

def Counterexample (p : Program) :=
  ∃ j h, Ran p j h ∧ Read h answer Assign.lengthKey (num (p.actualCount+1)) ∧
    Read h j Assign.lengthKey (num (p.expectedCount+1)) ∧
    (Number.ofNat (p.actualCount+1)).sameValue (.ofNat (p.expectedCount+1)) = false

theorem mismatch (allowed : supported p = true) (bad : check p = false) : Counterexample p := by
  obtain ⟨j,h,steps⟩ := ran allowed
  obtain ⟨left,right⟩ := steps.arrays.lengths
  refine ⟨j,h,steps,left,right,?_⟩
  cases outcome : (Number.ofNat (p.actualCount+1)).sameValue (.ofNat (p.expectedCount+1)) with
  | false => rfl
  | true =>
    have agree := Number.natural_injective (safe allowed).1 (safe allowed).2
      ((Number.sameValue_iff _ _).mp outcome)
    rw [check,allowed,decide_eq_true (Nat.succ.inj agree)] at bad
    cases bad

end JsProof.Test262.RegExpNest
