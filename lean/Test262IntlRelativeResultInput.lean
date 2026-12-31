import Test262IntlRelativeMatchResult
import ObjectIntlPhraseFormat

/-!
ECMA-402 §§18.3, 18.5. Use the en-US long future-second pattern
for positive, single-digit integers. The signed and unsigned paths
agree here. Classify singular vs. other before selecting the noun.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeResult
open Values Objects


open Intl.Options (ascii)
open Intl.Phrase (Sample Layout UnitId millesimal decimal wholeParts integer pattern noun)
open Intl.Relative (Part makeParts heap number text)
open IntlRelative (Execution seconds operations)
open IntlRelativeMatch (accepted)

def word := UnitId.second.word
def useForm (n : Nat) : Sample := if n = 1 then .one else .two
def initial : Part := ⟨ascii "literal",ascii "in ",none⟩
def body (n : Nat) : Part := ⟨ascii "integer",decimal n,some word⟩
def ending (n : Nat) : Part :=
  ⟨ascii "literal",32 :: noun .english .second (useForm n),none⟩
def segments (n : Nat) := [initial,body n,ending n]

def accepts (n : Nat) :=
  decide (0 < n ∧ n ≤ 9) && (Number.ofNat n).isFinite &&
    decide (millesimal (.ofNat n) = some (false,n * 1000)) &&
    decide (decimal n = [48+n])

structure Entered (n : Nat) : Prop where
  created : IntlRelative.Created
  typeofMethod : IntlRelative.Available .parts
  argument : Execution .parts (number (.ofNat n)) seconds (.normal ⟨.ofNat n,word⟩,heap)
  range : 0 < n ∧ n ≤ 9
  rounded : millesimal (.ofNat n) = some (false,n * 1000)
  digits : decimal n = [48+n]
  category : Intl.Phrase.cardinal false (useForm n) =
    (if n = 1 then .one else .other)
  expanded : makeParts word (pattern .english .second (useForm n)) (wholeParts false n) =
    segments n

theorem entered {n} (ok : accepts n = true) : Entered n := by
  rw [accepts,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
  have nv : Intl.Relative.Numeric operations heap (number (.ofNat n)) (.normal (.ofNat n),heap) :=
    Strings.coerce_iff.mp (by rfl)
  have sv : Intl.Relative.UnitText operations heap seconds (.normal word,heap) :=
    Strings.coerce_iff.mp (by rfl)
  refine ⟨IntlRelative.created,IntlRelative.available .parts,
    accepted .parts nv sv ok.1.1.2 (UnitId.strict .second),ok.1.1.1,ok.1.2,ok.2,?_,?_⟩
  · rw [useForm]
    split <;> rfl
  · have noGroup : wholeParts false n = [integer (decimal n)] := by
      rw [wholeParts,ok.2]
      rfl
    rw [noGroup,segments,ending,useForm]
    split <;> rfl

end JsProof.Test262.IntlRelativeResult
