import Test262TemporalFieldEventsOptions

/-!
From an existing Temporal object, clone the slots of the same family
or project the local date or time from an allowed ISO or UTC source.
String arguments use the existing ISO grammar and conversion relation.
Neither path touches the observed field bag.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)

inductive Extra where
  | clone (input : Input)
  | parsed (source : Text)
  deriving Repr, Lean.ToExpr

def allowedSource (f g : Family) :=
  f == g || match f,g with
  | .date,.dateTime | .date,.zonedDateTime
  | .time,.dateTime | .time,.zonedDateTime
  | .dateTime,.date | .dateTime,.zonedDateTime => true
  | _,_ => false

def copy (f : Family) (v : Payload) : Option Payload := do
  guard (allowedSource f v.family)
  if f = v.family then return v
  Constrain.finish f (← Constrain.toCivil v)

def extra (f : Family) : Extra → Option Payload
  | .parsed s => do
    let v ← ISO.convert f s
    guard (v.zone = .utc)
    return v.payload
  | .clone i => i.evaluate.bind (copy f)

inductive Copied (f : Family) (v : Payload) : Payload → Prop where
  | same : f = v.family → Copied f v v
  | project {a y} : allowedSource f v.family = true → f ≠ v.family →
      Constrain.toCivil v = some a → Constrain.Returned f a y → Copied f v y

inductive Source (f : Family) : Extra → Payload → Prop where
  | string {s v} : ISO.Parsed f s ⟨v,.utc⟩ → Source f (.parsed s) v
  | existing {i : Input} {v y} : i.evaluate = some v → i.Valid v →
      Copied f v y → Source f (.clone i) y

variable {f : Family} {v y : Payload} {q : Extra}

theorem copied (h : copy f v = some y) : Copied f v y := by
  obtain ⟨_,allowed,h⟩ := Assign.bind_some_iff.mp h
  split at h
  · cases h
    exact .same (by assumption)
  · obtain ⟨a,civil,finish⟩ := Assign.bind_some_iff.mp h
    exact .project (GeneratorMeta.guarded allowed) (by assumption) civil (Constrain.returned_iff.mp finish)

theorem extraChecked (h : extra f q = some y) : Source f q y := by
  cases q with
  | parsed s =>
    rw [extra] at h
    obtain ⟨v,read,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,ok,h⟩ := Assign.bind_some_iff.mp h
    cases v with
    | mk p zone =>
      cases h
      have valid := ISO.parsed read
      change guard (zone = ISO.Zone.utc) = (some _ : Option Unit) at ok
      unfold guard at ok
      split at ok
      · rename_i eq
        rw [eq] at valid
        exact .string valid
      · cases ok
  | clone i =>
    obtain ⟨v,start,done⟩ := Assign.bind_some_iff.mp h
    exact .existing start (TemporalConstruct.valid start) (copied done)

theorem Source.valid (h : Source f q y) : y.family = f ∧ y.valid = true := by
  cases h with
  | string good => exact ⟨good.brand,good.valid⟩
  | existing _ yes made =>
    cases made with
    | same eq => exact ⟨eq.symm,yes.2.2.2⟩
    | project _ _ _ state => exact ⟨state.family,state.valid⟩

end JsProof.Test262.TemporalFieldEvents
