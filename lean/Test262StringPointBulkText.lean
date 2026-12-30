import Test262StringPointBulkList

/-! Compressed proof of the full conversion sequence. One validated
code point is appended per step. The result is exact UTF-16 text. -/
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
open StringCodes (Fragment Converted Walk)

def repeated (piece : Text) : Nat → Text
  | 0 => []
  | n+1 => piece ++ repeated piece n

theorem units (piece : Text) (n : Nat) :
    (repeated piece n).length = n * piece.length := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [repeated,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem converted (h : World) (n : Nat) :
    Converted StringCalls.ops h (numeric n) (.normal (.ofNat n),h) :=
  Strings.coerce_iff.mp rfl

theorem emitted (h : World) (frag : Fragment (.ofNat cp) .points piece)
    (valid : Text.Valid acc) (room : acc.length + n * piece.length ≤ 9007199254740991) :
    Walk StringCalls.ops .points h acc (copies n (numeric cp))
      (.text (acc ++ repeated piece n),h) := by
  induction n generalizing acc with
  | zero =>
    rw [Nat.zero_mul] at room
    rw [repeated,List.append_nil]
    exact .done ⟨valid,room⟩
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n * piece.length),← Nat.add_assoc] at room
    rw [copies,List.replicate_succ,repeated,← List.append_assoc]
    apply Walk.more (converted _ _) frag
    exact ih (Text.valid_append.mpr ⟨valid,StringCodes.fragment_valid frag⟩)
      (by rw [List.length_append];exact room)

end JsProof.Test262.StringPointBulk
