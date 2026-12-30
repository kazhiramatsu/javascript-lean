import ObjectIntlCatalogZones
import ObjectIntlResolved

/-!
Constructor checks for canonical options. Uppercase currency
codes preserve their spelling, sanctioned unit identifiers are
well formed, and the two locale options follow ResolveLocale.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue
open Values (Text)
open Options (ascii field)
open Options.Record (result string)

def codeUpper (c : Nat) := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

theorem code_stable {x : Text} (ok : x.all upper = true) : x.map codeUpper = x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have cap := (of_decide_eq_true ok.1).2
    rw [List.map_cons,ih ok.2,codeUpper,ite_eq_right (fun h =>
      Nat.not_le_of_gt (by decide : 90 < 97) (Nat.le_trans h.1 cap))]

abbrev backend (xs : List Text) : Kind → Type
  | .calendars | .numerals | .collations => OptionsData xs
  | .zones => Zones xs
  | _ => Unit

def selected (xs : List Text) : (k : Kind) → backend xs k → Text → Option Text
  | .calendars,d,x | .numerals,d,x | .collations,d,x =>
    if inType x then some (picked d x) else none
  | .currencies,_,x => if currency x then some (x.map codeUpper) else none
  | .zones,d,x => lookup x d.records
  | .units,_,x => if supported x simple then some x else none

theorem valid {k xs} (book : Published k xs) (d : backend xs k) {x} (hit : x ∈ xs) :
    selected xs k d x = some x := by
  have ok := book.valid _ hit
  cases k with
  | calendars | numerals | collations =>
    change inType x = true at ok
    change OptionsData xs at d
    rw [selected,ite_eq_left ok,(picked_iff d x).mpr hit]
  | zones => exact primary d hit
  | currencies =>
    change currency x = true at ok
    have all : x.all upper = true := ((Bool.and_eq_true _ _).mp ok).2
    rw [selected,ite_eq_left ok,code_stable all]
  | units =>
    change supported x simple = true at ok
    rw [selected,ite_eq_left ok]

def propertyValue (k : Kind) (x : Text) :=
  result (ascii "en") [(k.name,x)]

theorem read (k : Kind) (x : Text) (h : Heap S) (call : Calls S) :
    let value := propertyValue k x
    let (i,t) := h.allocate value
    Get call t i (field k.name) (.object i) 1 (.normal (string x),t) := by
  have hit := Heap.node_allocate h (propertyValue k x)
  have slot : (propertyValue k x).own (field k.name) = some (.fresh (string x)) := by
    cases k <;> rfl
  exact ⟨_,.own hit slot,.data⟩

end JsProof.Objects.Intl.Catalogue
