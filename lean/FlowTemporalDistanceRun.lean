import FlowTemporalDistanceSteps
import FlowTemporalDistanceCompute

/-!
Check declaration instantiation before executing the full date
program. The final concrete state must extend the initial calendar
context and represent the result of the symbolic replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistanceComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalDistance (Action)
variable {xs ys : List Action} {x : Call}

open TemporalDistance (outer)
open TemporalMoveComposition (prepare_iff)
open TemporalDay (Extension)

def run (strict : Bool) (c : Context) (xs : List Action) (r : Host) (target : Object) :
    Plan S :=
  capture fun w a =>
    choose fun e =>
      before (fun _ _ => TemporalPlans.Trace
        (TemporalMoveComposition.prepare strict (outer xs)) ⟨target,[]⟩ () e) <|
      choose fun f =>
        after (steps strict r c e xs f) fun t b =>
          Extension w a t b ∧ ∃ last, TemporalMove.State r.prior c last f t b ∧
            last.tested = true ∧ Segment c {} xs last

def Executed (strict : Bool) (c : Context) (xs : List Action) (r : Host)
    (target : Object) (w : World S) (a : Calendars) (t : World S) (b : Calendars) : Prop :=
  ∃ e f last, TemporalMove.Prepared strict (outer xs) target e ∧
    TemporalDistance.Executes strict r c e w a xs f t b ∧ Extension w a t b ∧
    TemporalMove.State r.prior c last f t b ∧ last.tested = true ∧
    TemporalDistance.run c {} xs = some last

theorem execution_iff (domain : xs.all allowed) :
    Pass (run strict c xs r target) w a t b ↔ Executed strict c xs r target w a t b := by
  rw [run,capture_iff,choose_iff]
  constructor
  · rintro ⟨e,first⟩
    rw [before_iff,choose_iff] at first
    obtain ⟨prep,f,rest⟩ := first
    obtain ⟨ran,ext,last,state,tested,symb⟩ := after_iff.mp rest
    exact ⟨e,f,last,prepare_iff.mp prep,(steps_iff domain).mp ran,ext,state,tested,segment_iff.mp symb⟩
  · rintro ⟨e,f,last,prep,ran,ext,state,tested,symb⟩
    exact ⟨e,before_iff.mpr ⟨prepare_iff.mpr prep,choose_iff.mpr ⟨f,
      after_iff.mpr ⟨(steps_iff domain).mpr ran,ext,last,state,tested,segment_iff.mpr symb⟩⟩⟩⟩

theorem realized_iff (domain : xs.all allowed) :
    (∃ t b, Pass (run strict c xs r target) w a t b) ↔
    TemporalDistance.Realized strict c xs r w a target := by
  constructor
  · rintro ⟨t,b,run⟩
    obtain ⟨e,f,last,steps⟩ := (execution_iff domain).mp run
    exact ⟨e,f,t,b,last,steps⟩
  · rintro ⟨e,f,t,b,last,steps⟩
    exact ⟨t,b,(execution_iff domain).mpr ⟨e,f,last,steps⟩⟩

end JsProof.Test262.TemporalDistanceComposition
