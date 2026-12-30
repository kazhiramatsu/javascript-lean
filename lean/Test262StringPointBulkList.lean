import Test262StringPointBulkCounter
import ObjectArgumentOrdinary

/-! CreateListFromArrayLike visits every own data property in ascending
order, on the array produced by the writes. It does not use an iterator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPointBulk
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)
open Objects.FunctionDispatch.Effects (Collected ordinary listed)
open Objects.Arguments.Apply (Items Listed)

def copies (n : Nat) (v : Objects.Value) := List.replicate n v

theorem Full.read {h : World} (ready : Full v o bound)
    (node : h.node i = some o) (room : k+n ≤ bound) :
    Items getter h i k n (copies n v) := by
  induction n generalizing k with
  | zero => exact .done
  | succ n ih =>
    rw [← Nat.add_assoc,Nat.add_right_comm] at room
    have inRange := Nat.le_trans (Nat.le_add_right (k+1) n) room
    rw [copies,List.replicate_succ]
    exact .next ⟨_,.own node (ready.index inRange),.data⟩ (ih room)

theorem size (small : n ≤ Arrays.maxLength) :
    ArraySearch.toLength (ArraySearch.truncate (.ofNat n)) = n := by
  have safe : n ≤ 2^53 := Nat.le_trans small (by decide)
  unfold ArraySearch.truncate
  rw [Number.natural_exact safe]
  dsimp only
  rw [Nat.mul_div_cancel n (Nat.pow_pos (by decide : 0 < 2))]
  exact Nat.min_eq_left (Nat.le_trans small (by decide))

theorem collected {h : World} (ready : Full v o n)
    (node : h.node i = some o) (small : n ≤ Arrays.maxLength) :
    Collected (ordinary getter StringCalls.ops) h i n (copies n v) h := by
  apply listed
  · refine ⟨.ofNat n,⟨_,.own node ready.length,.data⟩,?_⟩
    rw [size small]
    exact ready.read node (Nat.le_of_eq (Nat.zero_add n))
  · exact Nat.le_of_eq List.length_replicate

end JsProof.Test262.StringPointBulk
