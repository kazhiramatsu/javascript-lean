import Test262StringBuildLibrary
import Test262UriBitsArithmetic

/-! A left-associated string append and an exact binary64 update. The
loop invariant is expressed in copies, independently of the script's
assertions. The count never passes 2^53 and every append must fit. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringRepeatLoop
open Objects
open Strings.Build (Method Fits copies copies_step copies_length copies_valid)
open StringScripts (World)
open Values (Number Text)

structure Cell where
  text : Text
  counter : Number
  deriving DecidableEq

def initial : Cell := ⟨[],.ofNat 0⟩
def state (block : Text) (i : Nat) : Cell := ⟨copies block i,.ofNat i⟩

def concat (s k : Text) : Option Text := do
  guard (Strings.allowed (s ++ k))
  return s ++ k

def advance (block : Text) (s : Cell) : Option Cell := do
  let t ← concat s.text block
  let i ← Compound.ArithmeticNumber.run s.counter (.ofNat 1) .add
  return ⟨t,i⟩

def test (n : Nat) (s : Cell) := s.counter.lt (.ofNat n)

abbrev Small (n : Nat) := n ≤ 2^53

def FitsAt (block : Text) (n : Nat) := Fits ArraySearch.limit (block.length * n)

variable {block : Text} {i n : Nat}

theorem guard_eq (le : i ≤ n) (bound : Small n) :
    test n (state block i) = decide (i < n) :=
  Number.natural_lt (Nat.le_trans le bound) bound

theorem step (valid : Text.Valid block) (bound : Small n) (fit : FitsAt block n)
    (lt : i < n) : advance block (state block i) = some (state block (i+1)) := by
  have size : block.length * (i+1) ≤ ArraySearch.limit :=
    Nat.le_trans (Nat.mul_le_mul_left _ lt) (Nat.le_trans fit (Nat.min_le_left ..))
  have full : Strings.allowed (copies block i ++ block) = true := by
    rw [← copies_step,Strings.allowed_iff]
    exact ⟨copies_valid valid _,by rw [copies_length];exact size⟩
  have joined : concat (copies block i) block = some (copies block (i+1)) := by
    rw [concat,full,copies_step]
    rfl
  have add := UriBits.add (x := i) (y := 1) (Nat.le_trans lt bound)
  dsimp only [advance,state]
  rw [joined]
  change (Compound.ArithmeticNumber.run _ _ _).bind _ = _
  rw [add]
  rfl

inductive Loop (block : Text) (n : Nat) : Cell → Nat → Cell → Prop where
  | stop : test n s = false → Loop block n s 0 s
  | more : test n s = true → advance block s = some t → Loop block n t k u →
      Loop block n s (k+1) u

theorem Loop.unique {s t v : Cell} {j k : Nat}
    (ran : Loop block n s j t) (also : Loop block n s k v) : j = k ∧ t = v := by
  induction ran generalizing k with
  | stop done =>
    cases also with
    | stop => exact ⟨rfl,rfl⟩
    | more yes => rw [done] at yes;cases yes
  | more yes updated _ ih =>
    cases also with
    | stop done => rw [done] at yes;cases yes
    | more _ next rest =>
      rw [updated] at next
      cases next
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem terminate (valid : Text.Valid block) (bound : Small n) (fit : FitsAt block n)
    (i remaining : Nat) (len : i + remaining = n) :
    Loop block n (state block i) remaining (state block n) := by
  induction remaining generalizing i with
  | zero =>
    rw [Nat.add_zero] at len
    subst i
    exact .stop (by rw [guard_eq (Nat.le_refl n) bound,decide_eq_false (Nat.lt_irrefl n)])
  | succ k ih =>
    have eq : (i+1) + k = n := by rw [Nat.add_assoc,Nat.add_comm 1];exact len
    have lt : i < n := by rw [← eq];exact Nat.le_add_right _ _
    exact .more (by rw [guard_eq (Nat.le_of_lt lt) bound,decide_eq_true lt])
      (step valid bound fit lt) (ih (i+1) eq)

theorem from_zero (valid : Text.Valid block) (bound : Small n) (fit : FitsAt block n) :
    Loop block n initial n (state block n) :=
  terminate valid bound fit 0 n (Nat.zero_add n)

end JsProof.Test262.StringRepeatLoop
