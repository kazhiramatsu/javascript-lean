import Test262IntlSegmentIndexLayout
import Test262IntlSegmentsProbe
import Test262CompoundNumbers
import Test262BigIntConversionCast
import ObjectIntlChoice

/-!
A closed expression language for the two lists of indices. Addition
rounds as a Number operation. BigInt(number) uses the integral-number
conversion. No index sign or fractional part is guessed by the reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentIndex
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii)
set_option exponentiation.threshold 4096
def big (n : Number) : Option V := do
  let .value z := BigIntConversion.number n | none
  return .primitive (.big z)

theorem exact {n z} : big n = some (.primitive (.big z)) ↔ NumberOps.Exact (.number n) z := by
  rw [← BigIntConversion.exact_iff,big]
  cases BigIntConversion.number n with
  | value m =>
    constructor
    · intro h;cases h;rfl
    · intro h;cases h;rfl
  | _ => exact ⟨(fun bad => by cases bad),fun bad => by cases bad⟩

def addTenth (n : Nat) : Option Number := do
  let x ← Decimal.ofParts false 1 (-1)
  Compound.ArithmeticNumber.sum (.ofNat n) x

def Index.value (n : Nat) : Index → Option V
  | .symbol => some (.symbol 13)
  | .literal z => some (.primitive (.big z))
  | .big z => IntlSegmentIndex.big (.ofInt z)
  | .bigLength => IntlSegmentIndex.big (.ofNat n)
  | .length => some (num n)
  | .nextTenth => (addTenth n).map fun x => .primitive (.number x)
  | .integer z => some (.primitive (.number (.ofInt z)))
  | .string s => some (.primitive (.text s))
  | .positiveInfinity => some (.primitive (.number .posInfinity))
  | .negativeInfinity => some (.primitive (.number .negInfinity))
  | .ordinaryString => some (.object 18)
  | .ordinaryNumber => some (.object 19)
  | .exotic => some (.object 20)

def values (n : Nat) : List Index → Option (List V)
  | [] => some []
  | x::xs => do return (← x.value n) :: (← values n xs)

inductive Evaluated (n : Nat) : List Index → List V → Prop
  | nil : Evaluated n [] []
  | cons {x : Index} : x.value n = some v → Evaluated n tail xs → Evaluated n (x::tail) (v::xs)

theorem evaluated {n : Nat} {indices : List Index} {xs : List V}
    (ran : values n indices = some xs) : Evaluated n indices xs := by
  induction indices generalizing xs with
  | nil => cases ran; exact .nil
  | cons x more ih =>
    rw [values] at ran
    obtain ⟨v,got,t⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨ys,every,rest⟩ := Assign.bind_some_iff.mp t
    cases rest
    exact .cons got (ih every)

def granularities : List V := [.undef,str "grapheme",str "word",str "sentence"]

namespace Choice
open Intl.Options.Choice (Input Initialized check chosen)

def read : V → Option (Input × Text)
  | .primitive .undef => some (.missing,ascii "grapheme")
  | .primitive (.text s) => some (.string s,s)
  | _ => none

def valid (x : V) :=
  match read x with
  | none => false
  | some (i,s) => check .granularity i s

def Accepted (x : V) := ∃ i s, read x = some (i,s) ∧ Initialized .granularity i s

theorem accepted {x} (ok : valid x = true) : Accepted x := by
  rw [valid] at ok
  cases h : read x with
  | none => rw [h] at ok; cases ok
  | some pair =>
    cases pair with
    | mk i s =>
      rw [h] at ok
      exact ⟨_,_,h,chosen ok⟩

theorem all : granularities.all valid = true := by kernel_rfl
end Choice

end JsProof.Test262.IntlSegmentIndex
