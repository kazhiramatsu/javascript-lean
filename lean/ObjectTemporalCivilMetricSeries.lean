import ObjectTemporalCivilMetricYear

/-!
Uniform interface for counted year loops. Arithmetic calendars use the
unbounded interval theorem. Each lunar query carries an additional
certificate of the inverse lookup and of the following year boundary.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.Temporal.CalendarYear
open Civil

inductive Series where
  | fixed (c : Calendar)
  | lunar (c : Metric.Lunar) (compact : Bool)
  deriving Lean.ToExpr, DecidableEq

namespace Series
def name : Series → String
  | .fixed c => c.name
  | .lunar c _ => c.system.name

def compact : Series → Bool
  | .fixed _ => false
  | .lunar _ b => b

def identify (id : String) (b : Bool) : Option Series := do
  if let some c := Metric.ofName id then return .lunar c b
  guard (!b)
  return .fixed (← ofName id)

def read : Series → Nat → Property → Answer
  | .fixed c => CalendarYear.read c
  | .lunar c _ => Metric.read c

def payload : Series → Kind → Nat → Payload
  | .fixed c => c.payload
  | .lunar c b => Metric.payload c b

def valid : Series → Kind → Nat → Bool
  | .fixed c => c.valid
  | .lunar c b => Metric.valid c b

def Observed : Series → Payload → Property → Answer → Prop
  | .fixed c => CalendarYear.Observed c
  | .lunar c _ => Metric.Observed c

def Certified : Series → Kind → Nat → Payload → Prop
  | .fixed c => CalendarYear.Starts c
  | .lunar c b => Metric.Starts c b

structure Starts (c : Series) (k : Kind) (y : Nat) (v : Payload) : Prop where
  start : Certified c k y v
  valid : v.valid = true
  kind : v.family = k.family
  getter : ∀ p z, Observed c v p z ↔ z = read c y p

theorem starts {c : Series} {k : Kind} {y : Nat} (ok : c.valid k y = true) :
    Starts c k y (c.payload k y) := by
  cases c with
  | fixed a =>
    have h := CalendarYear.starts (c:=a) (y:=y) (k:=k) ok
    exact ⟨h,h.valid,h.kind,CalendarYear.getter h⟩
  | lunar a b =>
    have h := Metric.starts (c:=a) (compact:=b) (y:=y) (k:=k) ok
    exact ⟨h,h.valid,h.kind,Metric.getter h⟩

end Series
end JsProof.Objects.Temporal.CalendarYear
