import ObjectIntlCollatorEqual
import ObjectStringIndex
import ObjectStringSegment
import Test262IntlPluralTextRadix
import ValueDomain

/-!
Diagnostic arguments are evaluated eagerly. Use UTF-16 code units even
for supplementary pairs. Show charCodeAt and the hexadecimal conversion
for every unit, then read the required prefix by substring.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorEqual
open Values Objects


open Intl.Options (ascii)
open Strings (Point Segment)

def escape : Text := [92,117,48,48,48,48]

def hex (n : Nat) := BigIntRadix.magnitude 16 n
def prefixOf (n : Nat) :=
  Segment.substring.answer escape (.natural 0) (some (.natural (escape.length-(hex n).length)))
def rendering (n : Nat) := prefixOf n ++ hex n
def escaped (s : Text) := s.flatMap rendering

def valid (x : Nat) := IntlPluralText.guardBand x &&
  decide ((hex x).length ≤ 4) && decide ((rendering x).length = 6)
def supported (s : Text) := Strings.allowed s && s.all valid && Strings.allowed (escaped s)

structure Display (s : Text) : Prop where
  input : Strings.allowed s = true
  output : Strings.allowed (escaped s) = true
  positions : ∀ i, ∀ hi : i < s.length,
    Point.charCodeAt.answer s (.natural i) = .number (Number.ofNat s[i]) ∧
    (Number.ofNat s[i]).finiteUnits = some (false,s[i] * 2^1074) ∧
    IntlPluralText.UniqueRadix .hex s[i] ∧ (hex s[i]).length ≤ 4 ∧ (rendering s[i]).length = 6

theorem display {s} (ok : supported s = true) : Display s := by
  rw [supported,Bool.and_eq_true,Bool.and_eq_true,checked_all] at ok
  have src := (Strings.allowed_iff.mp ok.1.1).1
  refine ⟨ok.1.1,ok.2,?_⟩
  intro i hi
  have it := ok.1.2 _ (List.getElem_mem hi)
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at it
  refine ⟨?_,Strings.code_unit_exact src hi,IntlPluralText.unique ?_ it.1.1 .hex,it.1.2,it.2⟩
  · rw [Strings.absolute hi,Point.present,Text.unitAt_get hi];rfl
  · exact Nat.lt_trans (src _ (List.getElem_mem hi)) (by decide)

def headText := ascii "Collator.compare considers "
def splitText := [41,32,8800,32]
def message (a b : Text) :=
  headText ++ a ++ [32,40] ++ escaped a ++ splitText ++ b ++ [32,40] ++ escaped b ++ [41,46]

end JsProof.Test262.IntlCollatorEqual
