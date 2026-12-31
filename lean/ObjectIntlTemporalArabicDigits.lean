import ObjectIntlRoundGlyphs
import ObjectIntlSystemDigitsTable
import ObjectIntlTemporalLimitDate
import ObjectIntlTemporalWallText

/-!
Localized ISO date fields. The decimal alphabet is identified through
the ECMA-402 numbering system table. Project the Arabic-Indic day and
month digits from each actual civil endpoint, before formatting text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalArabic
open Options (ascii)
open Values (Text)
open TemporalLimit (civil)
open TemporalWall (included inside)

def arab := Round.Alphabet.arab
def table : SystemDigits.Entry := ⟨ascii arab.label,.linear 0x660⟩

theorem listed : table ∈ SystemDigits.table :=
  .tail _ (.tail _ (.head _))

theorem linear : arab.table = (List.range 10).map (0x660 + ·) := by kernel_rfl

def localized (n : Nat) : Text := arab.localize ((Nat.toDigits 10 n).map Char.toNat)
def year (high : Bool) :=
  let z := (civil .date high).year
  localized ((if z ≤ 0 then 1-z else z).toNat)
def day (high : Bool) := localized (civil .date high).day
def month (high : Bool) := localized (civil .date high).month

theorem days : day true = [0x661,0x663] ∧ month true = [0x669] ∧
    day false = [0x661,0x669] := by decide +kernel

-- The visible numeric strings can be embedded with additional
-- direction marks, separators or leading zeroes.
def Present (needle subject : Text) := ∃ a b, subject = a ++ needle ++ b

def Layout (high : Bool) (value : Text) :=
  Present (year high) value ∧ Present (month high) value ∧ Present (day high) value

theorem stringHit {q x} (hit : Present q x) :
    included x q = .flag true := by
  obtain ⟨a,b,rfl⟩ := hit
  exact inside a q b

def literal (high : Bool) : Text :=
  year high ++ [45,0x660] ++ month high ++ [45] ++ day high

theorem witness (high) : Layout high (literal high) := by
  refine ⟨⟨[],[45,0x660] ++ month high ++ [45] ++ day high,?_⟩,
    ⟨year high ++ [45,0x660],[45] ++ day high,?_⟩,⟨year high ++ [45,0x660] ++ month high ++ [45],[],?_⟩⟩
  · unfold literal
    simp only [List.nil_append,List.append_assoc]
  · unfold literal
    simp only [List.append_assoc]
  · rw [List.append_nil]
    rfl

theorem upper : literal true = [0x662,0x667,0x665,0x667,0x666,0x660,45,0x660,0x669,45,0x661,0x663] :=
  by kernel_rfl

end JsProof.Objects.Intl.TemporalArabic
