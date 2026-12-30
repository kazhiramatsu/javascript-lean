import ObjectIntlLegacy
import ObjectIntlOptionBoxInputs

/-!
String boxes expose their length and character indices. All the DateTimeFormat
and NumberFormat option names miss those properties and the ordinary chain.
A direct object has a shorter chain than the primitive wrappers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.OptionBox
open Filter (State Memory record)
open Options (field keys)
abbrev Format := Legacy.Family

def fields : Legacy.Family → List String
  | .date => ["locale","calendar","day","month","year","numberingSystem","timeZone"]
  | .number => ["locale","minimumIntegerDigits","minimumFractionDigits","maximumFractionDigits",
      "numberingSystem","style","useGrouping"]

def vacant (k : Key) : Bool := decide
  (Specimen.foo.material.own k = none ∧ Specimen.text.material.own k = none)

theorem names (f : Format) : (keys f.service).all vacant = true := by
  cases f <;> rfl

theorem free {k : Key} (ok : vacant k = true) (p : Specimen) : p.material.own k = none := by
  have absent : Specimen.foo.material.own k = none ∧ Specimen.text.material.own k = none :=
    of_decide_eq_true ok
  cases p with
  | text => exact absent.2
  | foo => exact absent.1
  | _ => rfl

def blank (call : Calls State) (p : Specimen) (sym : SymbolId) (k : Key) :=
  Get call (ready false p sym) 8 k (.object 8) 3 (.normal .undef,ready false p sym)

theorem absent (call : Calls State) (p : Specimen) (sym : SymbolId) {k : Key}
    (ok : vacant k = true) : blank call p sym k := by
  have wrapper := (received false p sym).material
  have hole := free ok p
  refine ⟨none,?_,.absent⟩
  cases p with
  | plain => exact .parent wrapper hole rfl (.missing (o:={}) rfl rfl rfl)
  | _ =>
    exact .parent wrapper hole rfl (.parent (o:=record) rfl rfl rfl (.missing (o:={}) rfl rfl rfl))

inductive Walk (call : Calls State) (h : Memory) : List Key → Prop
  | done : Walk call h []
  | step : Get call h 8 k (.object 8) 3 (.normal .undef,h) →
      Walk call h rest → Walk call h (k::rest)

theorem walk (call : Calls State) (p : Specimen) (sym : SymbolId) {ks}
    (ok : List.all ks vacant = true) : Walk call (ready false p sym) ks := by
  induction ks with
  | nil => exact .done
  | cons k rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step (absent call p sym ok.1) (ih ok.2)

end JsProof.Objects.Intl.OptionBox
