import Test262TypedLocaleResizeDigits
import Test262BigIntWidthInputs
import ObjectTypedNatSchedule

/-!
Array.prototype.sort with no comparator orders UTF-16 strings.
The decimal keys of the supported nonnegative values range from
"0" through "10". Prove agreement for all pairs, including equal
values and the proper-prefix case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortResize
open Values Objects


open TypedArrays.NatSort (Grade scalar sign)
open TypedLocaleResize (decimal digits)
open ArraySort (lex)
set_option maxHeartbeats 1500000

def text : Objects.Value → Option Text
  | .primitive (.big z) => BigIntWidth.decimal z
  | .primitive (.number n) => NumberText.render n
  | _ => none

def compare (x y : Text) : Int :=
  if lex x y then (if lex y x then 0 else -1) else 1

def byText (x y : Objects.Value) : Option Int := do
  return compare (← text x) (← text y)

def rank (n : Nat) : Int :=
  if n = 10 then 2 else if n ≤ 1 then n else n+1

private def tested (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && tested p n

private theorem all {p n} (ok : tested p n = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i h;cases h
  | succ n ih =>
    obtain ⟨atN,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro i h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
    · cases eq;exact atN
    · exact ih rest i lt

private def spelling (x : Nat) :=
  decide (BigIntWidth.decimal (.ofNat x) = some (decimal x))

private def check (x y : Nat) :=
  decide (compare (decimal x) (decimal y) = sign (rank x) (rank y))

private theorem spelled : tested spelling 11 = true := by kernel_rfl
private theorem checked : tested (fun x => tested (check x) 11) 11 = true := by kernel_rfl

theorem exactText (big : Bool) {x : Nat} (small : x < 11) :
    text (scalar big x) = some (decimal x) := by
  cases big with
  | false => exact digits x small
  | true => exact of_decide_eq_true (all spelled x small)

theorem strings (big : Bool) {x y : Nat} (hx : x < 11) (hy : y < 11) :
    byText (scalar big x) (scalar big y) = some (sign (rank x) (rank y)) := by
  rw [byText,exactText big hx,exactText big hy]
  exact congrArg some (of_decide_eq_true (all (all checked x hx) y hy))
end JsProof.Test262.ArraySortResize
