import FlowTemporalRecordSeries

/-!
On an interpolated assertion perform ToPrimitive with the string hint
before the assertion. In this domain the record has no own string hook
and the prototype supplies Object.prototype.toString. The conversion
is read-only even when the observation is appended to another plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRecordComposition
open Objects Objects.Temporal TemporalRecord
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalid (Site Realm Fixture Attempt Operand Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalInfinity (Sequence)
open GeneratorMeta (V key ascii)
open Values (Text Datum)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z y m : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
  {helpers strict : Bool} {p : TemporalRecord.Program} {a : Attempt} {b : Option Fixture}
  {step : TemporalRecord.Step} {answer : ISO.Result} {test : Assertion}

open TemporalWrong (Displayed display)
open Conversion
variable {tests : List Assertion} {pos : Nat}

def showObject (fn j : ObjectId) : Code S Unit :=
  .read fun w =>
    match Exotic.run (display fn TemporalWorld.refuse) 1 w.heap (some .string) (.object j) with
    | some (.normal v,h) =>
      .write {w with heap := h} (ensure (decide (v = GeneratorMeta.str "[object Object]")))
    | _ => .blocked "object message conversion did not complete normally"

theorem shown (d : Displayed w fn (.object j)) :
    Runs sys (showObject fn j) w () t ↔ w = t := by
  cases d with
  | object _ ok =>
    have hit := (Exotic.run_iff (v := .object j) (hint := some .string)).mpr
      (show Exotic.Converts (display fn TemporalWorld.refuse) 1 w.heap (some .string) (.object j)
        (.normal (GeneratorMeta.str "[object Object]"),w.heap) from ok _)
    rw [showObject,Runs.read_iff,hit]
    rw [Runs.write_iff,ensure_iff]
    exact ⟨And.right, fun eq => ⟨decide_eq_true rfl,eq⟩⟩

def observe (fn j : ObjectId) (answer : ISO.Result) (test : Assertion) : Code S Unit :=
  seq (if test.interpolate then showObject fn j else .done ())
    (ensure (acceptsResult test.target answer))

theorem observe_iff (d : Displayed w fn (.object j)) :
    Runs sys (observe fn j answer test) w () t ↔ Observed fn j answer test w t := by
  have message : ∀ {u}, Runs sys (if test.interpolate then showObject fn j else .done ()) w () u ↔
      w = u := by
    intro u
    cases test.interpolate with
    | true => exact shown d
    | false => exact Runs.done_iff.trans ⟨And.right, fun eq => ⟨rfl,eq⟩⟩
  rw [observe,seq_iff]
  constructor
  · rintro ⟨_,msg,claim⟩
    cases message.mp msg
    exact ⟨fun _ => d,ensure_iff.mp claim⟩
  · rintro ⟨_,claim,rfl⟩
    exact ⟨_,message.mpr rfl,ensure_iff.mpr ⟨claim,rfl⟩⟩

theorem observed_frame (observed : Observed fn j answer test w t) : w.extendsHeap t :=
  observed.2.2 ▸ World.unchanged w

theorem readings_iff (bag : Stored r xs j w) (printer : Printable w r fn) :
    Runs sys (Flow.Series.compile (observe fn j answer) tests) w () t ↔
      Sequence (Observed fn j answer) tests w t :=
  series_iff observed_frame (fun e => observe_iff (printable (bag.preserved e) (printer.later e)))

theorem observations
    (h : TemporalInfinity.Series (Observed fn j answer) (fun _ _ _ => True) w pos tests t) :
    w = t ∧ ∀ x, x ∈ tests → acceptsResult x.target answer = true := by
  induction h with
  | done => exact ⟨rfl,fun _ bad => by cases bad⟩
  | next _ check _ ih =>
    refine ⟨check.2.2.trans ih.1,?_⟩
    intro x mem
    cases mem with
    | head => exact check.2.1
    | tail _ rest => exact ih.2 x rest

end JsProof.Test262.TemporalRecordComposition
