import Test262StringCasePlaneMachine
import Test262UriBitsArithmetic

/-! Ordinary dense-array reads, two independent SameValue assertions
and the exact binary64 loop update. The remaining number of iterations
serves as the decreasing argument. All slot reads must be in bounds. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringCasePlane
open Objects
open Values (Text Number)
open Strings.Casing (Direction)

open Assign (indexKey lengthKey)

def test (last i : Nat) : Bool := (Number.ofNat i).le (.ofNat last)

def update (i : Nat) :=
  Compound.ArithmeticNumber.run (.ofNat i) (.ofNat 1) .add

def Converted (ps : List Pair) (i : Nat) (d : Direction) (expected : Text) : Prop :=
  Strings.Casing.run d StringCalls.ops (realm ps) (.primitive (.text [i])) =
    some (.ok expected,realm ps)

def Iteration (ps : List Pair) (i : Nat) : Prop :=
  StringCodes.Selected (realm ps) .units (realm ps) ∧
  StringCodes.Walk StringCalls.ops .units (realm ps) [] [StringPointBulk.numeric i]
    (.text [i],realm ps) ∧
  Reads ps base (indexKey i) (.object (pairId i)) ∧
  ∃ p, atIndex ps i = some p ∧ Converted ps i .upper p.upper ∧
    Reads ps (pairId i) (indexKey 0) (.primitive (.text p.upper)) ∧
    Converted ps i .lower p.lower ∧
    Reads ps (pairId i) (indexKey 1) (.primitive (.text p.lower))

inductive Loop (ps : List Pair) (last : Nat) : Nat → Nat → Prop
  | stop : test last i = false → Loop ps last i i
  | step : test last i = true → Iteration ps i → update i = some (.ofNat (i+1)) →
      Loop ps last (i+1) final → Loop ps last i final

def Passed (ps : List Pair) (last : Nat) : Prop :=
  Arrays.literal (some 1) (items ps.length) = some (table ps.length) ∧
  (∀ p, Arrays.literal (some 1) (slots p) = some (pair p)) ∧
  Reads ps base lengthKey (.primitive (.number (.ofNat (last+1)))) ∧
  Loop ps last 0 (last+1)

theorem iteration {i n : Nat} (ok : i < n) (small : n ≤ 65536) : Iteration (rows n) i := by
  have valid := Nat.lt_of_lt_of_le ok small
  have fits : n ≤ Arrays.maxLength := Nat.le_trans small (by decide)
  have tabled := table_get (ps:=rows n) (i:=i)
    (by rw [total]; exact fits) (by rw [total]; exact ok)
  have hit := item ok
  have found := pair_get hit
  exact ⟨installed _,constructed valid _,tabled,_,hit,(direct .upper valid).runs _ _,
    found.1,(direct .lower valid).runs _ _,found.2⟩

theorem entry_required {ps : List Pair} {i : Nat} {p : Pair}
    (valid : i < 65536) (hit : atIndex ps i = some p) (ran : Iteration ps i) :
    p = entry i := by
  obtain ⟨_,_,_,q,read,up,_,down,_⟩ := ran
  rw [hit] at read
  cases Option.some.inj read
  unfold Converted at up down
  rw [(direct .upper valid).runs] at up
  rw [(direct .lower valid).runs] at down
  cases p
  cases up
  cases down
  rfl

theorem loop {last i left : Nat} (small : last + 1 ≤ 65536)
    (count : i + left = last + 1) : Loop (rows (last+1)) last i (last+1) := by
  have bound : last + 1 ≤ 2^53 := Nat.le_trans small (by decide)
  have less := Nat.le_trans (Nat.le_succ last) bound
  induction left generalizing i with
  | zero =>
    rw [Nat.add_zero] at count
    subst i
    apply Loop.stop
    rw [test,Number.natural_le bound less,decide_eq_false (Nat.not_succ_le_self _)]
  | succ left ih =>
    have more : i ≤ last := Nat.le_trans (Nat.le_add_right i left)
      (Nat.le_of_eq (Nat.succ.inj count))
    have within : i < last + 1 := Nat.succ_le_succ more
    apply Loop.step
    · rw [test,Number.natural_le (Nat.le_trans more less) less,decide_eq_true more]
    · exact iteration within small
    · exact UriBits.add (Nat.le_trans within bound)
    · apply ih
      rw [Nat.add_right_comm]
      exact count

theorem passed {last : Nat} (small : last + 1 ≤ 65536) : Passed (rows (last+1)) last := by
  refine ⟨built (by rw [total];exact Nat.le_trans small (by decide)),fun _ => rfl,?_,
    loop (left:=last+1) small (Nat.zero_add _)⟩
  have size := extent (rows (last+1))
  rw [total] at size
  exact size

theorem Loop.visited {ps : List Pair} {last start finish i : Nat}
    (run : Loop ps last start finish) (lo : start ≤ i) (hi : i < finish) :
    Iteration ps i := by
  induction run with
  | stop => exact False.elim (Nat.not_lt_of_le lo hi)
  | step _ body _ _ ih =>
    cases Nat.eq_or_lt_of_le lo with
    | inl eq => cases eq; exact body
    | inr less => exact ih less hi

theorem Passed.required {ps : List Pair} {last i : Nat} (ran : Passed ps last)
    (fits : last < 65536) (inside : i ≤ last) : atIndex ps i = some (entry i) := by
  have observed := ran.2.2.2.visited (Nat.zero_le i) (Nat.succ_le_succ inside)
  obtain ⟨_,_,_,p,hit,_⟩ := observed
  have eq := entry_required (Nat.lt_of_le_of_lt inside fits) hit
    (ran.2.2.2.visited (Nat.zero_le i) (Nat.succ_le_succ inside))
  exact hit.trans (congrArg some eq)

end JsProof.Test262.StringCasePlane
