import Test262ArgumentLengthViewProjection

/-! Complete ascending traversal from the newly measured length. Read the retained values before or after a truncation and use ordinary prototype lookup to fill missing elements. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def values (xs : List V) (k : Nat) : Nat → List V
  | 0 => []
  | n+1 => peek xs k :: values xs (k+1) n

theorem size (xs k n) : (values xs k n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [values,List.length_cons,ih]

theorem walked (strict xs n k count) (small : xs.length ≤ Arrays.maxLength)
    (room : k+count ≤ Arrays.maxLength) :
    let h := heap (changed strict xs n)
    PrefixReads ops subject h k count (values xs k count) h := by
  induction count generalizing k with
  | zero => exact .done
  | succ count ih =>
    have valid : k < Arrays.maxLength :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos count)) room
    refine .next (fetched.mpr (readIndex strict xs n k small valid)) ?_
    apply ih
    rw [Nat.succ_add]
    exact room

theorem measured (strict xs n) (room : n ≤ Arrays.maxLength) :
    let h := heap (changed strict xs n)
    Measured ops h subject n h :=
  ⟨_,_,ArraySearch.truncate (.ofNat n),fetched.mpr (observed ..),rfl,
    ArraySearch.length_nat (Nat.le_trans room (by decide))⟩

theorem collected (strict xs n budget) (small : xs.length ≤ Arrays.maxLength)
    (room : n ≤ Arrays.maxLength) (allowed : n ≤ budget) :
    let h := heap (changed strict xs n)
    Collected ops h subject budget (values xs 0 n) h :=
  ⟨_,_,measured strict xs n room,allowed,walked strict xs n 0 n small
    (by rw [Nat.zero_add]; exact room)⟩

end JsProof.Test262.ArgumentLengthView
