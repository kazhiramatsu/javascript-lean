import Test262JumpGroupValues
import Test262JumpGroupKeys
import Test262JumpGroupTrace

/-!
Whole-Script checks are sequenced over a single state. Only a normal loop exit can reach the assertions. Each source occurrence compares the final counter or index through SameValue. A reset touches count alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open Values (Text Number)

inductive Job where
  | numeric (op : Numeric) (limit : Nat)
  | keys (target : String) (msg : Text)
  | values (target : String) (msg : Text)
  deriving Lean.ToExpr

def action (ls : List String) : Job → Act
  | .numeric op n => op.action n ls
  | .keys target msg => wrap ls (keyLoop target msg) []
  | .values target msg => wrap ls (valueLoop target msg) []

def Executed (ls : List String) (job : Job) (s : State) (out : Out) :=
  match job with
  | .numeric op n => enters (op.model n) op.form.first (op.fuel n) ls (write .i 0 s) out
  | .keys target msg => Visited target msg ls s out
  | .values target msg => Drained target msg ls s out

theorem execution_iff {ls job s out} :
    action ls job s = some out ↔ Executed ls job s out := by
  cases job with
  | numeric => exact numeric_iff
  | keys => exact keys_iff
  | values => exact values_iff

structure Assertion where
  expected : Nat
  message : Text
  deriving Lean.ToExpr

def Assertion.test (p : Assertion) (n : Nat) : Bool :=
  decide (n ≤ 2^53) && (decide (p.expected ≤ 2^53) && decide (n = p.expected))

def Assertion.Holds (p : Assertion) (n : Nat) : Prop :=
  n ≤ 2^53 ∧ p.expected ≤ 2^53 ∧
  Harness.same (.number (.ofNat n)) (.number (.ofNat p.expected)) = true

theorem Assertion.valid {p : Assertion} {n} : p.test n = true ↔ p.Holds n := by
  unfold test Holds
  simp only [Bool.and_eq_true,decide_eq_true_eq,Harness.same_iff]
  constructor
  · rintro ⟨a,b,eq⟩
    exact ⟨a,b,by rw [eq]⟩
  · rintro ⟨a,b,eq⟩
    exact ⟨a,b,Number.natural_injective a b (Values.Datum.number.inj eq)⟩

structure Command where
  labels : List String
  job : Job
  onCount : Assertion
  onIndex : Option Assertion
  deriving Lean.ToExpr

def also (x : Option Assertion) (s : State) : Bool :=
  match x,s.i with
  | none,_ => true
  | some p,some n => p.test n
  | some _,none => false

def Also (x : Option Assertion) (s : State) : Prop :=
  match x,s.i with
  | none,_ => True
  | some p,some n => p.Holds n
  | some _,none => False

theorem also_iff {x s} : also x s = true ↔ Also x s := by
  unfold also Also
  cases x <;> cases s.i
  · exact ⟨fun _ => trivial,fun _ => rfl⟩
  · exact ⟨fun _ => trivial,fun _ => rfl⟩
  · exact ⟨fun bad => (by cases bad),False.elim⟩
  · exact Assertion.valid

abbrev Program := List Command

def verify : Program → State → Bool
  | [],_ => true
  | x :: xs,s =>
    match action x.labels x.job {s with count := 0} with
    | some (.normal _,t) => x.onCount.test t.count && (also x.onIndex t && verify xs t)
    | _ => false

inductive Reports : Program → State → Prop
  | done : Reports [] s
  | step : Executed x.labels x.job {s with count := 0} (.normal slot,t) →
      x.onCount.Holds t.count → Also x.onIndex t → Reports xs t → Reports (x :: xs) s

theorem verify_iff {p s} : verify p s = true ↔ Reports p s := by
  induction p generalizing s with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons x xs ih =>
    rw [verify]
    constructor
    · intro ok
      cases e : action x.labels x.job {s with count := 0} with
      | none => rw [e] at ok;cases ok
      | some val =>
        obtain ⟨exit,t⟩ := val
        rw [e] at ok
        cases exit <;> try cases ok
        next slot =>
          change (x.onCount.test t.count && (also x.onIndex t && verify xs t)) = true at ok
          rw [Bool.and_eq_true,Bool.and_eq_true,Assertion.valid,also_iff,ih] at ok
          exact .step (execution_iff.mp e) ok.1 ok.2.1 ok.2.2
    · intro h
      cases h with
      | step hit c i rest =>
        rw [execution_iff.mpr hit]
        simp only [Bool.and_eq_true,Assertion.valid,also_iff,ih]
        exact ⟨c,i,rest⟩

def check (p : Program) : Bool := !p.isEmpty && verify p {}

def Observed (p : Program) : Prop := p ≠ [] ∧ Reports p {}

theorem check_iff {p} : check p = true ↔ Observed p := by
  cases p with
  | nil => exact ⟨fun bad => (by cases bad),fun h => False.elim (h.1 rfl)⟩
  | cons x xs => exact ⟨fun h => ⟨(by intro bad;cases bad),verify_iff.mp h⟩,fun h => verify_iff.mpr h.2⟩

end JsProof.Test262.JumpGroup
