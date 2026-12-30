import Test262StringReplaceMathPuff
import Test262RegExpParse
import ObjectRegExpParentheses
import ObjectRegExpSearch

/-! Execute /(.+)/g on an arbitrarily long nonempty run of '1' units.
The greedy continuation reaches the end first. Its capture therefore
contains the whole subject and the next global attempt is a miss. -/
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
open RegExpCore.Consumption (dot dots)

def matcher : Code := ⟨.group 1 (.times 1 none true dot),1,true,false,false⟩

theorem parsed :
    RegExpSyntax.literal "/(.+)/g" = some ⟨matcher,[103]⟩ := rfl

def ones (n : Nat) : Text := copies [49] n

theorem size (n : Nat) : (ones n).length = n := by
  rw [ones,copies_length]
  exact Nat.one_mul _

theorem progress (i n lo : Nat) (k : Continue) :
    dots.step dots.run lo none (initial i (ones (n+1))) k =
      dots.run (lo-1) none (initial (i+1) (ones n)) k := by
  change (if lo = 0 ∧ i+1 = i then none else
    dots.run (lo-1) none (initial (i+1) (ones n)) k) = _
  exact ite_eq_right (fun h => Nat.succ_ne_self i h.2)

theorem greedy {k : Continue} (n i : Nat) (accept : k (initial (i+n) []) = some z) :
    dots.run 0 none (initial i (ones n)) k = some z := by
  induction n generalizing i with
  | zero =>
    rw [Repeat.greedy_branch (r := dots) (compiled false dot) (by decide) rfl]
    exact accept
  | succ n ih =>
    rw [Repeat.greedy_branch (r := dots) (compiled false dot) (by decide) rfl,progress]
    have next : k (initial (i+1+n) []) = some z := by
      rw [Nat.add_right_comm];exact accept
    rw [show 0-1 = 0 from rfl,ih _ next]
    rfl

def finish (n : Nat) : Cursor := (initial 0 (ones n)).store 1 (initial n [])

theorem matched (n : Nat) : matcher.attempt 0 (ones (n+1)) = some (finish (n+1)) := by
  let k : Continue := fun y => some ((initial 0 (ones (n+1))).store 1 y)
  change dots.run 1 none (initial 0 (ones (n+1))) k = _
  rw [Repeat.equation (r := dots) (compiled false dot),Repeat.frame,
    ite_eq_right (by decide),ite_eq_left (by decide),progress]
  apply greedy
  rw [Nat.add_comm 1]
  rfl

theorem no_empty (n : Nat) : matcher.attempt n [] = none := by
  let k : Continue := fun y => some ((initial n []).store 1 y)
  change dots.run 1 none (initial n []) k = _
  rw [Repeat.equation (r := dots) (compiled false dot),Repeat.frame,
    ite_eq_right (by decide),ite_eq_left (by decide)]
  rfl

theorem captured (n : Nat) : (finish n).slot 1 = some (ones n) := by
  rw [finish,Cursor.stored,Cursor.substring]
  change some ((ones n).take (n-0)) = _
  rw [Nat.sub_zero]
  exact congrArg some (List.take_of_length_le (Nat.le_of_eq (size n)))

end JsProof.Test262.StringReplaceMath
