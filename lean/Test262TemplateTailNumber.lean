import Test262TemplateCache
import Test262DecimalEquiv
import Test262CompoundNumbers

/-!
A safe natural counter uses the ordinary ECMAScript binary64 addition of the negated unit. Its dyadic numerator decreases by precisely one unit of scale and rounds back to the predecessor, including positive zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTail
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open Compound.ArithmeticNumber (sum)
open Values.Binary64 (integer_bound pack_fields infinity signBit)

def limit : Nat := 2^53

theorem test_zero {n : Nat} (safe : n ≤ limit) :
    (Number.ofNat n).strictEqual (Number.ofNat 0) = true ↔ n = 0 := by
  have h : (Int.ofNat n).natAbs ≤ 2^53 := safe
  have eq := Number.strict_int_iff (a := Int.ofNat n) (b := Int.ofNat 0) h (by decide)
  exact eq.trans ⟨fun e => Int.ofNat.inj e,fun e => congrArg Int.ofNat e⟩

theorem positive_sign (n : Nat) :
    ObjectBox.sign (.ofNat n) = false := by
  rw [ObjectBox.sign,Number.ofNat,Number.fromMagnitude,dite_eq_left (integer_bound n)]
  exact (pack_fields false (Nat.lt_of_le_of_lt (integer_bound n)
    (by decide : infinity < signBit))).1

theorem scaled {n : Nat} (safe : n ≤ limit) :
    NumberOps.numerator (.number (.ofNat n)) = some (Int.ofNat (n * NumberOps.scale)) := by
  rw [NumberOps.numerator,Number.natural_exact safe]
  rfl

def minusOne (n : Number) := sum n (Number.ofNat 1).negate

theorem precursor {n : Nat} (safe : n+1 ≤ limit) :
    ObjectBox.numeric false (.ofNat (n+1)) (Number.ofNat 1).negate =
      some (Number.ofNat n) := by
  have hi := scaled safe
  have lo : NumberOps.numerator (.number (Number.ofNat 1).negate) =
      some (-Int.ofNat NumberOps.scale) := by decide +kernel
  have sub : Int.ofNat ((n+1)*NumberOps.scale) + -Int.ofNat NumberOps.scale =
      Int.ofNat (n*NumberOps.scale) := by
    rw [Nat.succ_mul]
    change Int.ofNat (n*NumberOps.scale) + Int.ofNat NumberOps.scale + -Int.ofNat NumberOps.scale = _
    rw [← Int.sub_eq_add_neg,Int.add_sub_cancel]
  have sign : (decide (Int.ofNat (n*NumberOps.scale) < 0)) = false :=
    decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
  refine repack hi (repack lo ?_)
  change Decimal.ofRatio
    (decide (Int.ofNat ((n+1)*NumberOps.scale) + -Int.ofNat NumberOps.scale < 0) ||
      ((Int.ofNat ((n+1)*NumberOps.scale) + -Int.ofNat NumberOps.scale).natAbs == 0 &&
        ObjectBox.sign (.ofNat (n+1)) && ObjectBox.sign (Number.ofNat 1).negate))
    (Int.ofNat ((n+1)*NumberOps.scale) + -Int.ofNat NumberOps.scale).natAbs NumberOps.scale = _
  rw [sub,positive_sign,sign,Bool.and_false]
  exact Decimal.finite_roundtrip (Number.natural_exact (Nat.le_trans (Nat.le_succ n) safe))

theorem predecessor {n : Nat} (safe : n+1 ≤ limit) :
    minusOne (.ofNat (n+1)) = some (.ofNat n) := by
  have finite : (Number.ofNat (n+1)).isFinite = true :=
    (Number.finiteUnits_iff _).mp (by rw [Number.natural_exact safe]; rfl)
  have notNan : (Number.ofNat (n+1)).isNaN = false := by
    rw [← Bool.not_eq_true,Number.isNaN_iff]
    exact Number.natural_not_nan _
  unfold minusOne sum
  rw [finite,notNan]
  exact precursor safe

end JsProof.Test262.TemplateTail
