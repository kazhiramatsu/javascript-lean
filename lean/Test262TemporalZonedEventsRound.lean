import Test262TemporalDifferenceEvents
import ObjectTemporalRoundWall

/-!
Rounding a UTC wall time with an explicit sub-day increment.
First account for the unit's radix, then choose adjacent multiples
within the clock window. The calculation works on either side of the
epoch and rechecks the representable instant after rounding.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonedEvents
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
open TemporalFieldEvents (Fresh)
open TemporalDisplayEvents (reads)
open Rounding (interval signed Difference)
open Precision (Settings Fields)
open Options (Measure)

def parameters (b : Bag) : Option Fields := do
  let .text name := b.fetch (ascii "smallestUnit") | none
  let .integer n := b.fetch (ascii "roundingIncrement") | none
  let .text m := b.fetch (ascii "roundingMode") | none
  guard (1 ≤ n ∧ n ≤ 1000000000)
  return ⟨some name,some (.ofInt n),some m⟩

/-- UTC has a day of fixed length. Work within the selected wall
clock window, so a negative instant still rounds a positive residue. -/
def toWall (x : Int) (s : Settings) (k : Int) :=
  let block := Rounding.window s.unit
  let base := x / block * block
  base + signed s.mode (x - base) (k * s.increment)

def round (x : Int) (b : Bag) : Option Int := do
  let p ← parameters b
  let s ← p.check .zonedDateTime
  guard (s.unit.date = false)
  let k ← Rounding.step s.unit
  let out := toWall x s k
  guard (validInstant out)
  return out

structure Rounded (x : Int) (b : Bag) (out : Int) : Prop where
  valid : validInstant out = true
  result : ∃ p s k q n, parameters b = some p ∧ Precision.Accepted p .zonedDateTime s ∧
    s.unit.date = false ∧ Rounding.step s.unit = some k ∧
    Rounding.Interval x (Rounding.window s.unit) q ∧
    Difference s.mode (x - q * Rounding.window s.unit) (k * s.increment) n ∧
    out = q * Rounding.window s.unit + n

theorem rounded {x b out} (ok : round x b = some out) : Rounded x b out := by
  obtain ⟨p,params,h⟩ := Exact.next ok
  obtain ⟨s,checked,h⟩ := Exact.next h
  obtain ⟨_,time,h⟩ := Exact.next h
  obtain ⟨k,step,h⟩ := Exact.next h
  obtain ⟨_,bounded,h⟩ := Exact.next h
  cases h
  have validated := Precision.accepted checked
  have pos := Precision.scaled (Rounding.step_pos step) validated.lower
  unfold guard at time
  split at time
  · refine ⟨GeneratorMeta.guarded bounded,p,s,k,_,_,params,validated,by assumption,step,
      interval _ (Rounding.positive_window s.unit),?_,rfl⟩
    exact (Rounding.signed_iff pos).mp rfl
  · cases time

end JsProof.Test262.TemporalZonedEvents
