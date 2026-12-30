import Test262TemporalDifferenceEventsOperand

/-!
GetDifferenceSettings reads largestUnit, roundingIncrement, roundingMode
and smallestUnit before validating the pair. The observer consumes
only get steps of the shared plan. Parsing the four actual values and
validation of their order are required by the subsequent calculation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDifferenceEvents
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
open Options (Measure Field)
open Carry (Params Config)
open TemporalDisplayEvents (reads)

def resolve (f : Family) (b : Bag) (log : Events) : Option Params := do
  let plan ← Options.readOrder .difference f
  guard (verify b (reads plan))
  guard (checkLog (events b (reads plan)) log)
  parameters f b

structure Resolved (f : Family) (b : Bag) (log : Events) (p : Params) : Prop where
  options : ∃ plan, Options.readOrder .difference f = some plan ∧
    Reads b (reads plan) (results b (reads plan)) log
  values : parameters f b = some p

theorem resolved {f b log p} (ok : resolve f b log = some p) : Resolved f b log p := by
  obtain ⟨plan,order,ok⟩ := Exact.next ok
  obtain ⟨_,pass,ok⟩ := Exact.next ok
  obtain ⟨_,yes,ok⟩ := Exact.next ok
  rw [← log_eq (GeneratorMeta.guarded yes)]
  exact ⟨⟨plan,order,TemporalBagEvents.verifiedReads (GeneratorMeta.guarded pass)⟩,ok⟩

theorem Resolved.afterPrefix {f b log p} (r : Resolved f b log p) (early : Events) :
    ∃ plan out, Options.readOrder .difference f = some plan ∧
      TemporalBagEvents.run b (reads plan) early = some (out,early ++ log) := by
  obtain ⟨plan,order,read⟩ := r.options
  exact ⟨_,_,order,read.actual early⟩

end JsProof.Test262.TemporalDifferenceEvents
