import Test262UriWriteRound

/-!
The table is a dense array of selectable low or high units. Both reads return its own data property on an unchanged heap, for every possible accessor callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriWrite
open JsProof.Values JsProof.Objects
open UriCodec (Mode escape)
open UriEncode (Spelled cont trail two three four)
open UriBits (Extract extract)
open UriSurrogates (Make make_one make_two encoder indexed array)
open UriLiteral (Call)
open UriOctets (Val num op Exact Formatted format left right)
open NumericSpaces (Steps)

open Arrays (maxLength)

inductive Plan where
  | two | before | after
  | highs (lows : Text)
  | lows (highs : Text)
  deriving Repr,DecidableEq,Lean.ToExpr

def Plan.start : Plan → Nat
  | .two => 128
  | .before => 2048
  | .after => 0xE000
  | .highs _ => 0xD800
  | .lows _ => 0xDC00

def Plan.size : Plan → Nat
  | .two => 1920
  | .before => 53248
  | .after => 8192
  | .highs _ | .lows _ => 1024

def Plan.width : Plan → Nat
  | .highs xs | .lows xs => xs.length
  | _ => 1

def Plan.stop (p : Plan) := p.start + p.size
def Plan.calls (p : Plan) := p.size * p.width

def range (first value : Nat) := decide (first ≤ value ∧ value < first+1024)
def admissible (first : Nat) (xs : Text) :=
  decide (xs ≠ [] ∧ xs.length ≤ maxLength) && xs.all (range first)

def valid : Plan → Bool
  | .highs xs => admissible 0xDC00 xs
  | .lows xs => admissible 0xD800 xs
  | _ => true

theorem range_at {xs : Text} (ok : xs.all (range first) = true) (inside : j < xs.length) :
    first ≤ xs[j] ∧ xs[j] < first+1024 := by
  induction xs generalizing j with
  | nil => cases inside
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,range,decide_eq_true_eq] at ok
    cases j with
    | zero => exact ok.1
    | succ _ => exact ih ok.2 (Nat.lt_of_succ_lt_succ inside)

def ReadAt (xs : Text) (j item : Nat) :=
  StringUnits.DenseRead (array UriSurrogates.num xs) 1 j (UriSurrogates.num item)

/-- Both index1 and String.fromCharCode read the same own property. -/
theorem repeated (hit : ReadAt xs j v) (first second : Calls Unit) :
    Get first (array UriSurrogates.num xs) 1 (Assign.indexKey j) (.object 1) 1
      (.normal (UriSurrogates.num v),array UriSurrogates.num xs) ∧
    Get second (array UriSurrogates.num xs) 1 (Assign.indexKey j) (.object 1) 1
      (.normal (UriSurrogates.num v),array UriSurrogates.num xs) := ⟨hit first,hit second⟩

def Cell (m : Mode) (k : Plan) (i j : Nat) :=
  match k with
  | .two => j = 0 ∧ Small m i
  | .before | .after => j = 0 ∧ Medium m i
  | .highs xs => ∃ h : j < xs.length, ReadAt xs j xs[j] ∧ Pair m i xs[j]
  | .lows xs => ∃ h : j < xs.length, ReadAt xs j xs[j] ∧ Pair m xs[j] i

theorem cell (m : Mode) (safe : valid k = true) (lo : k.start ≤ i) (hi : i < k.stop)
    (inside : j < k.width) : Cell m k i j := by
  cases k with
  | two =>
    exact ⟨Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ inside),short m lo hi⟩
  | before =>
    exact ⟨Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ inside),
      medium m lo (Nat.lt_trans hi (by decide)) (.inl hi)⟩
  | after =>
    exact ⟨Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ inside),
      medium m (Nat.le_trans (by decide) lo) hi (.inr lo)⟩
  | highs xs =>
    rw [valid,admissible,Bool.and_eq_true,decide_eq_true_eq] at safe
    have item := range_at safe.2 inside
    exact ⟨inside,indexed UriSurrogates.num safe.1.2 inside,pair m ⟨lo,hi,item.1,item.2⟩⟩
  | lows xs =>
    rw [valid,admissible,Bool.and_eq_true,decide_eq_true_eq] at safe
    have item := range_at safe.2 inside
    exact ⟨inside,indexed UriSurrogates.num safe.1.2 inside,pair m ⟨item.1,item.2,lo,hi⟩⟩

end JsProof.Test262.UriWrite
