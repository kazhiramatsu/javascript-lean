import Test262RegExpEscape
import ObjectStringIndex

/-! A single String substitution. The hexadecimal spelling used by
the assertion is derived independently by codePointAt(0) and a
base-sixteen rendering on exact two-digit nonnegative integers. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpEscapeLoop
open Values (Text Number)
open Objects
open Objects.Strings (Point)

structure Template where
  before : Text
  after : Text
  deriving Lean.ToExpr, Repr

def Template.fill (t : Template) (s : Text) := t.before ++ s ++ t.after

def numeral (u : Nat) := if u < 10 then 48 + u else 97 + (u-10)

def twoDigits (u : Nat) : Text := [numeral (u/16),numeral (u%16)]

def base16 (s : Text) : Option Text := do
  let n ← Text.codePointAt s 0
  guard (16 ≤ n ∧ n < 256)
  return twoDigits n

theorem same_digit (u : Nat) : numeral u = Objects.RegExpEscape.hex u := by
  rw [numeral,Objects.RegExpEscape.hex]
  split
  next => exact Nat.add_comm _ _
  next no =>
    have enough := Nat.le_of_not_gt no
    calc
      _ = (u-10) + (10+87) := Nat.add_comm _ _
      _ = u+87 := by rw [← Nat.add_assoc,Nat.sub_add_cancel enough]

theorem two_exact (low : 16 ≤ n) (high : n < 256) :
    0 < n / 16 ∧ n / 16 < 16 ∧ n % 16 < 16 ∧
    Objects.RegExpEscape.readByte (numeral (n/16)) (numeral (n%16)) = some n := by
  rw [same_digit,same_digit]
  exact ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr low,
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr high,
    Nat.mod_lt _ (by decide),Objects.RegExpEscape.byte_exact high⟩

structure Radix16 (s text : Text) (n : Nat) : Prop where
  point : Text.PointAt s 0 n
  receiver : Point.codePointAt.answer s (.natural 0) = .number (.ofNat n)
  exactNumber : (Number.ofNat n).finiteUnits = some (false,n * 2^1074)
  radix : ArraySearch.truncate (.ofNat 16) = .natural 16
  low : 16 ≤ n
  high : n < 256
  digits : text = twoDigits n
  decoded : Objects.RegExpEscape.readByte (numeral (n/16)) (numeral (n%16)) = some n

theorem rendered (ok : base16 s = some text) : ∃ n, Radix16 s text n := by
  obtain ⟨n,hit,done⟩ := Assign.bind_some_iff.mp ok
  by_cases bound : 16 ≤ n ∧ n < 256
  · simp only [guard,ite_eq_left bound] at done
    cases done
    have size : 0 < s.length :=
      Nat.lt_of_not_ge (fun tooSmall => by
        have gone := Text.codePointAt_none.mpr tooSmall
        rw [gone] at hit;cases hit)
    refine ⟨n,Text.codePointAt_iff.mp hit,?_,
      Number.natural_exact (Nat.le_trans (Nat.le_of_lt bound.2) (by decide)),
      ArraySearch.trunc_nat (by decide),bound.1,bound.2,rfl,(two_exact bound.1 bound.2).2.2.2⟩
    rw [Strings.absolute size,Point.present,hit];rfl
  · simp only [guard,ite_eq_right bound] at done
    cases done

end JsProof.Test262.RegExpEscapeLoop
