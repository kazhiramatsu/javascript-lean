import Test262UriAsciiUpper

/-!
Bounded searches stop at the first matching element. The reserved list excludes the separately tested number sign. Both dense literal tables are checked against the abstract sets in §19.2.6 at every ASCII position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriAscii
open JsProof.Values JsProof.Objects
open UriCodec (Mode escape preserve hex)
open UriSurrogates (Make make_one decoder encoder indexed array)
open UriLiteral (Call)
open NumericSpaces (Steps)

def reserved : Text := [59,47,63,58,64,38,61,43,36,44]
def unescaped : Text := [45,95,46,33,126,42,39,40,41] ++
  (List.range 26).map (65+·) ++ (List.range 26).map (97+·) ++ (List.range 10).map (48+·)

def units (u : Nat) : Text := [u]
def cell (u : Nat) := Objects.Value.primitive (.text [u])

def find (u : Nat) : Text → Option Nat
  | [] => none
  | v::xs => if u = v then some 0 else (find u xs).map Nat.succ

inductive Searched (u : Nat) : Text → Option Nat → Prop where
  | done : Searched u [] none
  | found : Searched u (u::xs) (some 0)
  | next (different : u ≠ v) (more : Searched u xs result) :
      Searched u (v::xs) (result.map Nat.succ)

theorem searched (u : Nat) (xs : Text) : Searched u xs (find u xs) := by
  induction xs with
  | nil => exact .done
  | cons v xs ih =>
    rw [find]
    split
    next eq => subst v;exact .found
    next no => exact .next no ih

theorem Searched.exact (ok : Searched u xs r) : find u xs = r := by
  induction ok with
  | done => rfl
  | found => rw [find,ite_eq_left rfl]
  | next no _ ih => rw [find,ite_eq_right no,ih]

theorem Searched.hit (ok : Searched u xs (some i)) :
    ∃ h : i < xs.length, xs[i] = u ∧ ∀ j, (lt : j < i) → xs[j]'(Nat.lt_trans lt h) ≠ u := by
  induction xs generalizing i with
  | nil => cases ok
  | cons x xs ih =>
    have eq := ok.exact
    rw [find] at eq
    split at eq
    next same =>
      cases eq
      exact ⟨Nat.zero_lt_succ _,same.symm,fun _ impossible => nomatch impossible⟩
    next no =>
      cases result : find u xs with
      | none => rw [result] at eq;cases eq
      | some a =>
        rw [result] at eq
        cases eq
        have looked := searched u xs
        rw [result] at looked
        obtain ⟨h,value,early⟩ := ih looked
        refine ⟨Nat.succ_lt_succ h,value,?_⟩
        intro j before
        cases j with
        | zero => exact Ne.symm no
        | succ j => exact early j (Nat.lt_of_succ_lt_succ before)

theorem Searched.miss (ok : Searched u xs none) (inside : i < xs.length) : xs[i] ≠ u := by
  induction xs generalizing i with
  | nil => cases inside
  | cons x xs ih =>
    have eq := ok.exact
    rw [find] at eq
    split at eq
    next => cases eq
    next no =>
      cases i with
      | zero => exact Ne.symm no
      | succ i =>
        have miss : find u xs = none := by cases h : find u xs <;> rw [h] at eq <;> first | rfl | cases eq
        rw [← miss] at ih
        exact ih (searched u xs) (Nat.lt_of_succ_lt_succ inside)

def Dense (xs : Text) := ∀ i, (h : i < xs.length) →
  StringUnits.DenseRead (array cell xs) 1 i (cell xs[i])

theorem reserved_reads : Dense reserved := fun _ h => indexed cell (by decide) h

theorem unescaped_reads : Dense unescaped := fun _ h => indexed cell (by decide) h

def compares (u : Nat) :=
  decide (((find u reserved).isSome || decide (u = 35)) = preserve .uri u ∧
    (find u unescaped).isSome = UriEncode.always u)

set_option maxHeartbeats 1800000 in
theorem coverage : NumericSpaces.checks compares 0 128 = true := by kernel_rfl

theorem lists (small : u < 128) :
    ((find u reserved).isSome || decide (u = 35)) = preserve .uri u ∧
    (find u unescaped).isSome = UriEncode.always u :=
  of_decide_eq_true ((NumericSpaces.checks_iff _ _ _).mp coverage u (Nat.zero_le _) small)

end JsProof.Test262.UriAscii
