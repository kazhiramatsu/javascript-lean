import ObjectIntlCatalogProbe

/-!
ECMA-402 (2026), §§8.3.2, 12.3 and 12.5.1. The English
DisplayNames instance has fallback none. The calendars are Unicode
type identifiers already normalized in the supported catalog or in
the fixed helper. The currency branch operates on ASCII uppercase
codes. The actual strings in the locale data are unconstrained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Table
open Values (Text)

inductive Subject where
  | calendar | currencyCode

def Subject.kind : Subject → Kind
  | .calendar => .calendars
  | .currencyCode => .currencies

def canonical : Subject → Text → Option Text
  | .calendar,x =>
    if LocaleOptions.inType x then some (x.map Language.lower) else none
  | .currencyCode,x =>
    if currency x then some (x.map codeUpper) else none

theorem unchanged {s : Subject} {x} (shape : wellFormed s.kind x = true) :
    canonical s x = some x := by
  cases s with
  | calendar =>
    change inType x = true at shape
    rw [inType,Bool.and_eq_true] at shape
    rw [canonical,ite_eq_left shape.1,of_decide_eq_true shape.2]
  | currencyCode =>
    change currency x = true at shape
    rw [canonical,ite_eq_left shape,code_stable ((Bool.and_eq_true ..).mp shape).2]

abbrev Fields := Text → Option Text

def identify (f : Fields) (s : Subject) (x : Text) : Option (Option Text) :=
  (canonical s x).map f

structure English (xs : List Text) (s : Subject) where
  fields : Fields
  visible : ∀ x ∈ xs, ∃ name, fields x = some name
  complete : s = .currencyCode → ∀ x, currency x = true →
    ∀ name, fields x = some name → x ∈ xs

theorem display {s : Subject} {xs} (p : Published s.kind xs) (d : English xs s) :
    Loop (fun x => ∃ name, identify d.fields s x = some (some name)) xs := by
  apply loop
  intro x hit
  obtain ⟨n,entry⟩ := d.visible _ hit
  exact ⟨n,by rw [identify,unchanged (p.valid x hit),Option.map_some,entry]⟩

def Checked (xs : List Text) (s : Subject) (f : Fields) (x : Text) :=
  match identify f s x with
  | none => False
  | some none => supported x xs = false
  | some (some _) => s = Subject.currencyCode → supported x xs = true

theorem checked {s : Subject} (d : English xs s) (x : Text) (ok : wellFormed s.kind x = true) :
    Checked xs s d.fields x := by
  unfold Checked identify
  rw [unchanged ok,Option.map_some]
  cases h : d.fields x with
  | none =>
    cases ha : supported x xs with
    | false => rfl
    | true =>
      obtain ⟨_,good⟩ := d.visible x (supported_iff.mp ha)
      rw [h] at good
      cases good
  | some n =>
    intro r
    subst s
    exact supported_iff.mpr (d.complete rfl x ok _ h)

def CalendarChecks (xs : List Text) (d : English xs .calendar) :=
  Loop (fun x => ∃ name, identify d.fields .calendar x = some (some name)) xs ∧
  ∀ helper, (∀ x ∈ helper, inType x = true) →
    Loop (Checked xs .calendar d.fields) helper

theorem calendars (p : Published .calendars xs) (d : English xs .calendar) :
    CalendarChecks xs d :=
  ⟨display (s:=.calendar) p d,fun _ ok => loop fun x hit => checked d x (ok x hit)⟩

end JsProof.Objects.Intl.Catalogue.Table
