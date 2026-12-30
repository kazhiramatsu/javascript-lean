import Test262TemporalFieldEventsFields
import Test262TemporalDisplayEventsPlan

/-!
Check option values through the factory or update read order. The
combined trace must consist of the full field prefix followed by exactly
the option suffix. The same options observer can also run in isolation,
after a successful clone, cross-type conversion or ISO string parse.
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

open Objects.Temporal.Options (Step)
open TemporalDisplayEvents (reads validStep)

def kind (update : Bool) : Options.Kind := if update then .patch else .factory

def allowed (b : Bag) (update : Bool) : Step → Bool
  | .get .overflow =>
    match b.fetch (ascii "overflow") with
    | .text x => decide (x = ascii "constrain")
    | _ => false
  | .get .disambiguation =>
    match b.fetch (ascii "disambiguation") with
    | .text x => decide (x = ascii "compatible")
    | _ => false
  | .get .offset =>
    match b.fetch (ascii "offset") with
    | .text x => decide (x = ascii (if update then "prefer" else "reject"))
    | _ => false
  | _ => false

def accepted (f : Family) (update : Bool) (b : Bag) (log : Events) :=
  (Options.readOrder (kind update) f).any fun plan =>
    verify b (reads plan) && plan.all (allowed b update) &&
    checkLog (events b (reads plan)) log

structure Settings (f : Family) (update : Bool) (b : Bag) (log : Events) : Prop where
  checked : ∃ plan, Options.readOrder (kind update) f = some plan ∧
    Reads b (reads plan) (results b (reads plan)) log ∧ plan.all (allowed b update) = true

theorem settings {f update b log} (h : accepted f update b log = true) :
    Settings f update b log := by
  unfold accepted at h
  cases rule : Options.readOrder (kind update) f with
  | none => rw [rule] at h; cases h
  | some plan =>
    rw [rule] at h
    dsimp only [Option.any] at h
    rw [Bool.and_eq_true,Bool.and_eq_true] at h
    rw [← log_eq h.2]
    exact ⟨plan,rule,TemporalBagEvents.verifiedReads h.1.1,h.1.2⟩

variable {f : Family} {update : Bool} {b o : Bag} {early later : Events}

theorem combined
    (h : Reads b (accesses f update) (results b (accesses f update)) early)
    (opts : Settings f update o later) :
    ∃ plan args values, Options.readOrder (kind update) f = some plan ∧
      TemporalBagEvents.run b (accesses f update) [] = some (args,early) ∧
      TemporalBagEvents.run o (reads plan) early = some (values,early ++ later) ∧
      TemporalBagEvents.run o (reads plan) [] = some (values,later) := by
  obtain ⟨plan,yes,saw,_⟩ := opts.checked
  exact ⟨plan,_,_,yes,h.actual [],saw.actual early,saw.actual []⟩

end JsProof.Test262.TemporalFieldEvents
