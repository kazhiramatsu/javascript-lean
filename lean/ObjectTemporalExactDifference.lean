import ObjectTemporalExactResidual

/-!
An exact difference uses the family's default precision. Calendar
units operate on dates in ISO or UTC. Fixed units retain the integer
coordinate and must recover it from the output fields. A year-month
coordinate is measured in months, independently of the reference day.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Exact
open Rounding (Civil orient toward)
open Options (Measure)

inductive Scale where
  | iso
  | fixed (format : Rounding.Form)

def scale : Family → Measure → Option Scale
  | .date,.year | .dateTime,.year | .zonedDateTime,.year => some .iso
  | .yearMonth,.year => some (.fixed .yearsMonths)
  | .yearMonth,.month => some (.fixed .months)
  | .date,.day | .dateTime,.day | .zonedDateTime,.day => some (.fixed .days)
  | .instant,.hour | .time,.hour | .dateTime,.hour | .zonedDateTime,.hour => some (.fixed .hours)
  | .instant,.second | .time,.second | .dateTime,.second
  | .zonedDateTime,.second => some (.fixed .seconds)
  | _,_ => none

def coordinate : Payload → Option Int
  | .time t => some t.ns
  | p => ISO.Bounds.metric p

def run (since : Bool) (a b : Payload) : Scale → Option Duration
  | .iso =>
    (Rounding.civil a).bind (fun x =>
      (Rounding.civil b).bind (fun y => calendar since x y))
  | .fixed f =>
    (coordinate a).bind (fun x =>
      (coordinate b).bind (fun y => Rounding.display f (orient since (y-x))))

def compute (since : Bool) (u : Measure) (a b : Payload) :=
  if a.family = b.family then (scale a.family u).bind (run since a b) else none

inductive Derivation (since : Bool) (a b : Payload) (d : Duration) : Scale → Prop where
  | iso {x y} : Rounding.civil a = some x → Rounding.civil b = some y →
      Calendar since x y d → Derivation since a b d .iso
  | fixed {x y f} : coordinate a = some x → coordinate b = some y →
      Rounding.Display f (orient since (y-x)) d → Derivation since a b d (.fixed f)

structure Result (since : Bool) (u : Measure) (a b : Payload) (d : Duration) : Prop where
  same : a.family = b.family
  chosen : ∃ f, scale a.family u = some f ∧ Derivation since a b d f
  valid : d.valid = true

variable {a b : Payload} {since : Bool} {u : Measure} {d : Duration} {f : Scale}

theorem derive (h : run since a b f = some d) : Derivation since a b d f := by
  cases f with
  | iso =>
    rw [run] at h
    obtain ⟨x,one,h⟩ := next h
    obtain ⟨y,two,h⟩ := next h
    exact .iso one two (exact_calendar h)
  | fixed format =>
    rw [run] at h
    obtain ⟨x,one,h⟩ := next h
    obtain ⟨y,two,h⟩ := next h
    exact .fixed one two (Rounding.displayed h)

theorem Derivation.valid (h : Derivation since a b d f) : d.valid = true := by
  cases h with
  | iso _ _ cert =>
    obtain ⟨_,_,_,balance⟩ := cert
    exact balance.valid
  | fixed _ _ h => exact h.valid

theorem computed (h : compute since u a b = some d) : Result since u a b d := by
  unfold compute at h
  split at h
  · next same =>
    obtain ⟨f,chosen,h⟩ := next h
    have proof := derive h
    exact ⟨same,⟨f,chosen,proof⟩,proof.valid⟩
  · cases h

end JsProof.Objects.Temporal.Exact
