import ObjectIntlLunarCompareDate
import ObjectIntlLunarCompareDigits

/-!
Three paths through the month decoder. Hebrew title aliases map Adar
and Adar II to the same code. The East Asian leap suffix requires an
integer prefix but never passes the unary-plus branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCompare
open Temporal.Civil
open Values (Text Number)
open Options (ascii)
open NumberSpan (Item)

inductive Title where
  | tishri | heshvan | kislev | tevet | shevat | adari | adar | adarii | nisan | iyar | sivan | tamuz | av | elul

def Title.label : Title → Text
  | .tishri => ascii "Tishri"
  | .heshvan => ascii "Heshvan"
  | .kislev => ascii "Kislev"
  | .tevet => ascii "Tevet"
  | .shevat => ascii "Shevat"
  | .adari => ascii "Adar I"
  | .adar => ascii "Adar"
  | .adarii => ascii "Adar II"
  | .nisan => ascii "Nisan"
  | .iyar => ascii "Iyar"
  | .sivan => ascii "Sivan"
  | .tamuz => ascii "Tamuz"
  | .av => ascii "Av"
  | .elul => ascii "Elul"

def Title.code : Title → Code
  | .tishri => ⟨1,false⟩
  | .heshvan => ⟨2,false⟩
  | .kislev => ⟨3,false⟩
  | .tevet => ⟨4,false⟩
  | .shevat => ⟨5,false⟩
  | .adari => ⟨5,true⟩
  | .adar => ⟨6,false⟩
  | .adarii => ⟨6,false⟩
  | .nisan => ⟨7,false⟩
  | .iyar => ⟨8,false⟩
  | .sivan => ⟨9,false⟩
  | .tamuz => ⟨10,false⟩
  | .av => ⟨11,false⟩
  | .elul => ⟨12,false⟩

def dictionary (text : Text) : Option String :=
  if text = ascii "Tishri" then some "M01" else
  if text = ascii "Heshvan" then some "M02" else
  if text = ascii "Kislev" then some "M03" else
  if text = ascii "Tevet" then some "M04" else
  if text = ascii "Shevat" then some "M05" else
  if text = ascii "Adar I" then some "M05L" else
  if text = ascii "Adar" then some "M06" else
  if text = ascii "Adar II" then some "M06" else
  if text = ascii "Nisan" then some "M07" else
  if text = ascii "Iyar" then some "M08" else
  if text = ascii "Sivan" then some "M09" else
  if text = ascii "Tamuz" then some "M10" else
  if text = ascii "Av" then some "M11" else
  if text = ascii "Elul" then some "M12" else
  none

theorem aliases (a : Title) :
    decimal a.label = none ∧ dictionary a.label = some a.code.text := by
  cases a <;> exact ⟨rfl,rfl⟩

inductive Month where
  | ordinal (n : Nat)
  | named (code : String)
  deriving DecidableEq, Repr

def padded (m : Nat) (leap : Bool) :=
  let initial := if m < 10 then "M" ++ "0" else "M"
  initial ++ toString m ++ if leap then "L" else ""

theorem pad (m : Nat) (leap : Bool) : padded m leap = (Code.mk m leap).text := rfl

def numericStart : Text → Bool
  | [] => false
  | d::_ => decide (48 ≤ d ∧ d ≤ 57)

theorem starts {n xs} (h : Label n xs) (ys : Text) :
    numericStart (xs ++ ys) = true := by
  induction h generalizing ys with
  | @first d small =>
    exact decide_eq_true ⟨Nat.le_add_right 48 d,
      Nat.add_le_add_left (show d ≤ 9 from Nat.le_of_lt_succ small) 48⟩
  | more _ _ ih => rw [List.append_assoc];exact ih _

def month (lunar hebrew : Bool) (t : Text) : Option Month :=
  match decimal t with
  | some n => some (if lunar then .named (padded n false) else .ordinal n)
  | none =>
    if !lunar then none else if hebrew then (dictionary t).map Month.named else
    let p := scan t 0
    if numericStart t && decide (p.2 = bis) then some (.named (padded p.1 true)) else none

inductive Labelled : Bool → Bool → Text → Month → Prop
  | plain {n t} (ok : Digits n t) : Labelled false false t (.ordinal n)
  | title (a : Title) : Labelled true true a.label (.named a.code.text)
  | regular {n t} (ok : Digits n t) : Labelled true false t (.named (Code.mk n false).text)
  | leap {n t} (ok : Digits n t) : Labelled true false (t ++ bis) (.named (Code.mk n true).text)

theorem readMonth {l h t m} (ok : Labelled l h t m) : month l h t = some m := by
  unfold month
  cases ok with
  | plain ok => rw [(exactValue ok).numeric];rfl
  | title a => rw [(aliases a).1];exact congrArg (Option.map Month.named) (aliases a).2
  | regular ok => rw [(exactValue ok).numeric];exact congrArg (fun t => some (Month.named t)) (pad _ _)
  | leap ok =>
    obtain ⟨miss,hit,_⟩ := bisSuffix ok
    rw [miss]
    change (if numericStart _ && decide ((scan _ _).2 = bis) then some (Month.named (padded (scan _ _).1 true)) else none) = _
    rw [hit,starts ok.label]
    exact congrArg (fun t => some (Month.named t)) (pad _ _)

end JsProof.Objects.Intl.LunarCompare
