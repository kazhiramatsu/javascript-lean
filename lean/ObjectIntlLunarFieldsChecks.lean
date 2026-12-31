import ObjectIntlLunarFieldsAnchor
import ObjectIntlLunarFieldsSearch
import ObjectIntlTemporalWallPattern
import ObjectArraySearchWindow
import ObjectStringCopies

/-!
Check the actual values returned by the first match. The Type/Source
callback compares strings in both cases, including abstract equality for
the source tag. Match the unpadded spelling before attempting the
StringPad fallback. Reads are over the same result heap for all keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarFields
open Values (Text Number)
open NumberSpan (Item Origin)
open Options (ascii field)
open TemporalEra (decimal)

open TemporalWall (heap)
open ArraySearch (toLength truncate)
open Strings.Build (pad)

def owns (side : Option Origin) (key : Text) (p : Item) :=
  decide (p.kind = key) && match side with
  | none => true
  | some s => decide (p.origin.name = s.name)

def spelling (n : Nat) (u : Text) :=
  decide (u = decimal n) || decide (u = pad .start (decimal n) 2 [48])

def accepts (ps : List Item) (side : Option Origin) (key : Text) (n : Nat) :=
  decide (n ≤ 9999) && match find (owns side key) ps with
  | some u => spelling n u
  | none => false

def checks (ps : List Item) (side : Option Origin) (x : Fields) :=
  decide (ps.length ≤ Arrays.maxLength) &&
    accepts ps side (ascii "relatedYear") x.year &&
    accepts ps side (ascii "month") x.month &&
    accepts ps side (ascii "day") x.day

def Observed (ps : List Item) (side : Option Origin) (key : Text) (n : Nat) : Prop :=
  toLength (truncate (.ofNat n)) = n ∧
  ∃ v : Text, Search (heap side.isSome ps) side.isSome (owns side key) 0 ps (some v) ∧
    (v = decimal n ∨ (v ≠ decimal n ∧ v = pad .start (decimal n) 2 [48]))

structure Matched (ps : List Item) (side : Option Origin) (x : Fields) : Prop where
  pairs : Destructured x
  year : Observed ps side (ascii "relatedYear") x.year
  month : Observed ps side (ascii "month") x.month
  day : Observed ps side (ascii "day") x.day

theorem observed {ps : List Item} {side key n}
    (small : ps.length ≤ Arrays.maxLength) (yes : accepts ps side key n = true) :
    Observed ps side key n := by
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨size,hit⟩ := yes
  have scan := ordered (owns side key) side.isSome small
  refine ⟨ArraySearch.length_nat (Nat.le_trans size (by decide)),?_⟩
  cases e : find (owns side key) ps with
  | none => rw [e] at hit; cases hit
  | some v =>
    rw [e] at scan hit
    change spelling n v = true at hit
    refine ⟨v,scan,?_⟩
    by_cases same : v = decimal n
    · exact .inl same
    · rw [spelling,decide_eq_false same,Bool.false_or] at hit
      exact .inr ⟨same,of_decide_eq_true hit⟩

theorem matched {ps side x} (yes : checks ps side x = true) : Matched ps side x := by
  rw [checks,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨small,y⟩,m⟩,d⟩ := yes
  exact ⟨destructured _,observed small y,observed small m,observed small d⟩

end JsProof.Objects.Intl.LunarFields
