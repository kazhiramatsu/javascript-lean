import Test262IntlPluralTextRadix
import ObjectStringConversion
import ObjectStringCase
import ObjectStringSegment
import ObjectStringIndex

/-!
The diagnostic starts with a radix-16 Number string. Check the
radix bounds, perform default Unicode uppercasing, then apply the
actual slice on four zeroes. The slice clamps five-digit scalars.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCaseDotted
open Values Objects


open Strings
set_option exponentiation.threshold 4096

def hex (n : Nat) := BigIntRadix.magnitude 16 n
def caps (n : Nat) := Casing.transform .upper (hex n)
def padding (n : Nat) := Segment.slice.answer [48,48,48,48] (.natural (caps n).length) none
def digits (n : Nat) := padding n ++ caps n

def valid (n : Nat) := decide (n < 2^20) && IntlPluralText.guardBand n &&
  Strings.allowed (hex n) && Strings.allowed (digits n) &&
  decide ((digits n).length = max 4 (caps n).length)

structure Rendered (n : Nat) : Prop where
  radix : IntlPluralText.UniqueRadix .hex n
  raw : Text.Representable (hex n)
  casing : Casing.Transformed .upper (hex n) (caps n)
  safe : Text.Representable (digits n)
  width : (digits n).length = max 4 (caps n).length

theorem rendered {n} (ok : valid n = true) : Rendered n := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,Strings.allowed_iff,Strings.allowed_iff] at ok
  exact ⟨IntlPluralText.unique ok.1.1.1.1 ok.1.1.1.2 .hex,ok.1.1.2,
    Casing.transform_iff.mp rfl,ok.1.2,ok.2⟩

def readUnits (s : Text) := Strings.allowed s && s.all valid

structure ReadUnits (s : Text) : Prop where
  valid : Text.Representable s
  atIndex : ∀ i, ∀ hi : i < s.length,
    Point.charCodeAt.answer s (.natural i) = .number (Number.ofNat s[i]) ∧
    (Number.ofNat s[i]).finiteUnits = some (false,s[i]*2^1074) ∧ Rendered s[i]

theorem readUnits_sound {s} (ok : readUnits s = true) : ReadUnits s := by
  rw [readUnits,Bool.and_eq_true,Strings.allowed_iff,Values.checked_all] at ok
  refine ⟨ok.1,fun i hi => ⟨?_,Strings.code_unit_exact ok.1.1 hi,
    rendered (ok.2 _ (List.getElem_mem hi))⟩⟩
  rw [Strings.absolute hi,Point.present,Text.unitAt_get hi];rfl

end JsProof.Test262.IntlCaseDotted
