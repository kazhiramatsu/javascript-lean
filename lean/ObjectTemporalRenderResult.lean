import ObjectTemporalRenderISO
import ObjectTemporalRenderDuration

/-!
Canonical ISO strings, default annotations, and UTC zoned strings.
An explicit precision is decoded from the smallest unit. An automatic
precision must be backed by an absent option. Duration formatting
emits the time components with their ISO designators.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Render
open Rounding (Civil orient toward)
open Options (Measure ascii)
open Values (Text)

open Rounding (Mode)
open Options (Field)

def requested (v : Option Text) : Option Precision :=
  match v with
  | none => some .auto
  | some x => (Options.unitName x).bind precision

def normal (v : Option Text) := v.isNone || decide (v = some (ascii "auto"))

def defaults (get : Field → Option Text) :=
  normal (get .calendarName) && normal (get .timeZoneName) && normal (get .offset) &&
    (get .fractionalSecondDigits).isNone && (get .timeZone).isNone

def render (p : Precision) (m : Mode) (v : Payload) (s : Text) : Bool :=
  match v with
  | .duration d => describe m p d s
  | _ =>
    if p = Precision.auto then checkISO p v s
    else (Rounding.compute m p.measure 0 v).any (fun (w : Payload) => w.valid && checkISO p w s)

inductive Displayed (p : Precision) (m : Mode) (v : Payload) (s : Text) : Prop where
  | full : p = .auto → Encoded p v s → Displayed p m v s
  | rounded {w} : p ≠ .auto → Rounding.Rounded m p.measure 0 v w → w.valid = true →
      Encoded p w s → Displayed p m v s
  | period {d r} : v = .duration d → (p ≠ .auto ∧ p ≠ .minute) →
      ClockResult false m p.measure d r → durationText p r = s → Displayed p m v s

variable {p : Precision} {m : Mode} {v : Payload} {s : Text}
  {get : Field → Option Text}

theorem displayed (ok : render p m v s = true) : Displayed p m v s := by
  unfold render at ok
  split at ok
  · obtain ⟨shape,_,good,text⟩ := described ok
    exact .period rfl shape good text
  · split at ok
    · next auto => exact .full auto (checkedISO ok)
    · next fixed =>
      cases eq : Rounding.compute m p.measure 0 v <;> rw [eq] at ok
      · cases ok
      obtain ⟨valid,format⟩ := Bool.and_eq_true_iff.mp ok
      exact .rounded fixed (Rounding.computed eq) valid (checkedISO format)

def check (get : Field → Option Text) (m : Mode) (v : Payload) (s : Text) :=
  defaults get && (requested (get .smallestUnit)).any (fun q => render q m v s)

structure TextResult (get : Field → Option Text) (m : Mode) (v : Payload) (s : Text) : Prop where
  annotations : defaults get = true
  printed : ∃ p, requested (get .smallestUnit) = some p ∧ Displayed p m v s

theorem checked (h : check get m v s = true) : TextResult get m v s := by
  obtain ⟨annotations,done⟩ := Bool.and_eq_true_iff.mp h
  cases eq : requested (get .smallestUnit) <;> rw [eq] at done
  · cases done
  exact ⟨annotations,_,eq,displayed done⟩

end JsProof.Objects.Temporal.Render
