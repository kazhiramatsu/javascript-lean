import Test262TemporalComposeEventsRead

/-!
Check both the declared constructor family and the method selected
by the spelling of the receiver variable. Even where no helper checks
the returned value the conversion and every arithmetic step must succeed.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalComposeEvents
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
open TemporalFieldEvents (numeric Converted converted computed Resolved resolved accesses
  Fresh)
open TemporalBagEvents.Read (binding clear compare empty bag array)

def check (p : Program) :=
  p.site.target.admitted && p.mode.allowed p.input.family &&
    trace p.mode p.fields p.seen && p.input.evaluate.any (fun v => (produce v p.fields p.mode).isSome)

structure Evaluation (p : Program) (v out : Payload) : Prop where
  target : p.site.target.Listed
  source : p.input.evaluate = some v
  valid : p.input.Valid v
  family : p.mode.allowed v.family = true
  reads : Argument p.mode p.fields p.seen
  result : Result v p.fields out p.mode

theorem evaluated {p} (ok : check p = true) : ∃ v out, Evaluation p v out := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨listed,allowed⟩,logs⟩,run⟩ := ok
  cases hit : p.input.evaluate with
  | none => rw [hit] at run; cases run
  | some v =>
    rw [hit] at run
    obtain ⟨out,value⟩ := TemporalFieldEvents.present
      (x := produce v p.fields p.mode) run
    have valid := TemporalConstruct.valid hit
    rw [← valid.2.2.1] at allowed
    exact ⟨_,_,TemporalBuiltin.listed listed,hit,valid,allowed,argument logs,produced value⟩

end JsProof.Test262.TemporalComposeEvents
