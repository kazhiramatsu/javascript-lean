import Test262ArrayReserveSyntax
import Test262CompoundNumbers
import ObjectCompoundPower
import Test262Reflexivity

/-!
For an implementation-approximated power use a premise only at this
occurrence, then perform the outer binary64 addition or subtraction. No
power assumption is applied after arithmetic or ToLength.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayReserve
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)

open Objects.Compound.Power (Engine Inputs ExactAt)
open ArraySearch (truncate toLength limit)
set_option exponentiation.threshold 4096

def Size.arithmetic (s : Size) (power : Number) : Option Number :=
  if s.amount = 0 then some power
  else
    let d := Number.ofNat s.amount
    Compound.ArithmeticNumber.sum power (if s.negative then d.negate else d)

def Size.number (s : Size) := s.arithmetic (.ofNat (2^s.power))

def Size.Yields (s : Size) (n : Number) : Prop :=
  Inputs 2 s.power ∧ ∀ impl : Engine, ExactAt impl 2 s.power →
    s.arithmetic (impl (.ofNat 2) (.ofNat s.power)) = some n

def Size.resolve (s : Size) : Option Number := do
  guard (decide (s.power ≤ 53 ∧ 2^s.power ≤ 2^53))
  s.number

theorem Size.yields {s : Size} {n : Number} (ok : s.resolve = some n) : s.Yields n := by
  obtain ⟨_,bounded,computed⟩ := unpack ok
  obtain ⟨small,target⟩ := of_decide_eq_true (guarded bounded)
  refine ⟨⟨Number.natural_exact (by decide),
    Number.natural_exact (Nat.le_trans small (by decide)),Number.natural_exact target⟩,?_⟩
  intro impl exactAt
  exact (congrArg s.arithmetic exactAt).trans computed

def measured (n : Number) := toLength (truncate n)

-- These lengths are not calculated in unbounded arithmetic.
theorem rounded : (Size.mk 53 false 1).resolve = some (.ofNat (2^53)) := by kernel_rfl
theorem clamped : measured (.ofNat (2^53)) = limit := by
  rw [measured,ArraySearch.trunc_nat (by decide),toLength,Nat.min_eq_right (by decide)]

theorem spliced_tie : (Size.mk 53 true 1).resolve = some (.ofNat limit) := by kernel_rfl

theorem first_room : (Size.mk 32 true 1).resolve = some (.ofNat Arrays.maxLength) := by
  kernel_rfl
end JsProof.Test262.ArrayReserve
