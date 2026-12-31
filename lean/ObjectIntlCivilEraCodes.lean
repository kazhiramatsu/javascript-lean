import ObjectIntlCivilEraDate
import ObjectTemporalCivilEra

/-!
Derive the era classification from the shared civil model. For
two-era systems the displayed label depends on the side of year 1,
not on the actual year number. Japanese eras use exact June dates.
The ISO input has already been constructed in UTC.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CivilEra
open Temporal.Civil (System Place Era Eras)
open Options (ascii)
open Values (Text)

def positive (s : System) (y : Year) : Bool :=
  match s.plan 1 with
  | none => false
  | some z => decide (z.start ≤ y.date.makeDay)

def phase (s : System) (y : Year) : Int := if positive s y then 1 else 0

def position (s : System) (y : Year) : Place :=
  match s.eras with
  | .japanese => ⟨y.iso,6,15⟩
  | _ => ⟨phase s y,1,1⟩

def code (s : System) (y : Year) := (s.eras.read (position s y)).map Era.name

def Agrees (s : System) (y : Year) (p : Place) : Prop :=
  match s.eras with
  | .japanese => p = ⟨y.iso,6,15⟩
  | .paired .. | .ethiopic => (0 < p.year ↔ positive s y = true)
  | _ => True

theorem same {s y p} (ready : Agrees s y p) :
    (s.eras.read p).map Era.name = code s y := by
  unfold code position phase
  unfold Agrees at ready
  cases k : s.eras with
  | japanese => rw [k] at ready; change p = _ at ready;rw [ready]
  | absent | single _ => rfl
  | paired a b =>
    rw [k] at ready
    change 0 < p.year ↔ positive s y = true at ready
    cases h : positive s y with
    | true => rw [Eras.read,Temporal.Civil.pair,ite_eq_left (ready.mpr h)]; rfl
    | false =>
      have neg : ¬ 0 < p.year := fun h' => Bool.false_ne_true (h.symm.trans (ready.mp h'))
      rw [Eras.read,Temporal.Civil.pair,ite_eq_right neg];rfl
  | ethiopic =>
    rw [k] at ready
    change 0 < p.year ↔ positive s y = true at ready
    cases h : positive s y with
    | true => rw [Eras.read,ite_eq_left (ready.mpr h)];rfl
    | false =>
      have neg : ¬ 0 < p.year := fun h' => Bool.false_ne_true (h.symm.trans (ready.mp h'))
      rw [Eras.read,ite_eq_right neg];rfl

theorem before : code (.fixed .civil) .y600 = some "bh" := by kernel_rfl
theorem after : code (.fixed .civil) .y2025 = some "ah" := by kernel_rfl

end JsProof.Objects.Intl.CivilEra
