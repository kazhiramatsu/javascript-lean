import ObjectTemporalGregorianFields
import Test262TemporalAccessor

/-!
Validate the supplied Gregorian calendar tag, select Gregorian
calendar semantics, and run the common ISO field and epoch arithmetic.
The zone name resides beside the epoch value, so an identifier read
never depends on local time or the host default zone.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalGregorian
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalAccessor (Row Realm Source Site Live Lookup)
open Objects.Temporal.Gregorian (Zone)
open Projection (Scalar)

/-- The last argument at the calendar position has already been
evaluated. Keep its identity separate from ISO field validation. -/
def calendar (k : Literal) : Bool :=
  decide (k = .text Gregorian.id)

def shape : Family → List Literal → Option (Zone × List Literal)
  | .date,[y,m,d,k] => do
    guard (calendar k)
    return (.plain,[y,m,d])
  | .dateTime,[y,m,d,h,min,s,ms,us,ns,k] => do
    guard (calendar k)
    return (.plain,[y,m,d,h,min,s,ms,us,ns])
  | .monthDay,[m,d,k,y] => do
    guard (calendar k)
    return (.plain,[m,d,.missing,y])
  | .yearMonth,[y,m,k,d] => do
    guard (calendar k)
    return (.plain,[y,m,.missing,d])
  | .zonedDateTime,[.big ns,.text zone,k] => do
    guard (calendar k)
    let z ← Zone.parse zone
    return (z,[.big ns,.text (ascii "UTC")])
  | _,_ => none

def extract : Source → Option (Zone × Payload)
  | .fromISO .. => none
  | .construct p => do
    guard (p.args.all Literal.safe)
    let (z,ys) ← shape p.family p.args
    let v ← Input.evaluate ⟨p.family,ys⟩
    return (z,v)

inductive Converted : Source → Zone → Payload → Prop where
  | construct {p : Input} {z ys v} :
      (∀ a, a ∈ p.args → a.Exact) →
      shape p.family p.args = some (z,ys) →
      Input.Valid ⟨p.family,ys⟩ v →
      Converted (.construct p) z v

variable {source : Source} {zone : Zone} {payload : Payload}

theorem converted (hit : extract source = some (zone,payload)) :
    Converted source zone payload := by
  cases source with
  | fromISO => cases hit
  | construct p =>
    cases safe : p.args.all Literal.safe with
    | false => rw [extract,safe] at hit; cases hit
    | true =>
      rw [extract,safe] at hit
      change (shape p.family p.args).bind _ = _ at hit
      cases shapeOK : shape p.family p.args with
      | none => rw [shapeOK] at hit; cases hit
      | some pair =>
        obtain ⟨z,ys⟩ := pair
        rw [shapeOK] at hit
        change (Input.evaluate ⟨p.family,ys⟩).bind _ = _ at hit
        cases step : Input.evaluate ⟨p.family,ys⟩ with
        | none => rw [step] at hit; cases hit
        | some result =>
          rw [step] at hit
          cases hit
          exact .construct (TemporalConstruct.exact_args safe) shapeOK (TemporalConstruct.valid step)

theorem Converted.spec (ok : Converted source zone payload) :
    payload.family = source.family ∧ payload.valid = true := by
  cases ok with
  | construct _ _ valid => exact valid.2.2

end JsProof.Test262.TemporalGregorian
