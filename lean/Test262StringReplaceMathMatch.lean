import Test262StringReplaceMathGreedy
import ObjectRegExpCaptureArray
import ObjectRegExpRender

/-! The two searches start at zero and at the end respectively.
Project the matched substring, index, first capture and no named groups
of the only returned result, preserving the numbered slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceMath
open Objects
open Values (Text Number Datum)
open StringScripts (World)
open Strings.Build (copies copies_length copies_valid)
open Objects.Compound.Power (Engine ExactAt Inputs)

open RegExpCore
open RegExpReplace (Material)
open StringBraced (text)

def hit (n : Nat) : Hit := ⟨initial 0 (ones n),finish n⟩

def material (a : Hit) : Material :=
  ⟨a.start.substring a.stop,a.start.index,[a.stop.slot 1],.undef⟩

def entire (s : Text) : Material := ⟨s,0,[some s],.undef⟩

theorem full_text (n : Nat) : (hit n).start.substring (hit n).stop = ones n := by
  change (ones n).take (n-0) = _
  rw [Nat.sub_zero]
  exact List.take_of_length_le (Nat.le_of_eq (size n))

theorem result (n : Nat) :
    (hit n).values 1 = [some (text (ones n)),some (text (ones n))] ∧
      material (hit n) = entire (ones n) := by
  constructor
  · rw [Hit.values,Hit.full,full_text,cells,Cursor.value]
    change some (text (ones n)) :: some (match (finish n).slot 1 with
      | some s => text s
      | none => Value.undef) :: [] = _
    rw [captured]
  · rw [material,full_text]
    change Material.mk (ones n) 0 [(finish n).slot 1] .undef = _
    rw [captured]
    rfl

theorem first (n : Nat) :
    matcher.Selected (ones (n+1)) .posZero (some (hit (n+1))) := by
  unfold Code.Selected
  rw [show matcher.start .posZero = 0 by rfl]
  dsimp only
  rw [ite_eq_left (Nat.zero_le _)]
  exact .found (matched n)

theorem last_index (n : Nat) : last (some (hit n)) = n := rfl

theorem second (n : Nat) (precise : ArraySearch.truncate (.ofNat n) = .natural n)
    (small : n ≤ ArraySearch.limit) :
    matcher.Selected (ones n) (.ofNat n) none := by
  have start : matcher.start (.ofNat n) = n := by
    change ArraySearch.toLength (ArraySearch.truncate (.ofNat n)) = n
    rw [precise,ArraySearch.toLength,Nat.min_eq_left small]
  unfold Code.Selected
  rw [start]
  dsimp only
  rw [ite_eq_left (Nat.le_of_eq (size n).symm),
    List.drop_eq_nil_of_le (Nat.le_of_eq (size n))]
  exact .exhausted (no_empty n)

end JsProof.Test262.StringReplaceMath
