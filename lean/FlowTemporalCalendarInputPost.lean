import FlowTemporalCalendarInputRun
import FlowTemporalFutureCells

/-!
Each call allocates one fresh result or one caught error. Charge the
fixtures separately, counting symbols independently of object indices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInputComposition
open Objects Objects.Temporal TemporalCalendarInput
open TemporalInvalid (Realm Ready text)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalCalendar (Cell Row Sample)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalFuture (calendarIndex literals)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalCalendarInput.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x y : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
  {a : Intrinsics} {q : Route} {l d : List Literal} {arg : V} {fault : Fault}
open TemporalTextComposition (pick pick_iff)
open TemporalFutureComposition (resolve resolve_iff gate gate_iff Enters getter getter_iff)
open TopLevel (Env)
variable {e b : Env} {scriptBody : Script}
open TemporalFutureComposition (Growth add creation exception array_growth tuple_growth
  walk_growth literal_growth rowObjects rowSymbols setup_growth)


def objects : Script → Nat
  | .once _ => 1
  | .again .. => 2
  | .bad _ rows => rowObjects rows + 1 + rows.length
  | .values xs => 1 + xs.length
  | .spread => 3

def symbols : Script → Nat
  | .bad _ rows => rowSymbols rows
  | _ => 0

theorem success_growth (h : Success strict env r a q i x w t) : Growth w t 1 0 := by
  obtain ⟨_,_,_,_,_,_,hit,_⟩ := h
  exact (creation hit).2

theorem twice_growth (h : Both strict r a i w t q) : Growth w t 3 0 := by
  cases q with
  | instanceCall => cases h
  | ctor f l d =>
    cases d with
    | cons => cases h
    | nil =>
      obtain ⟨_,_,_,_,_,_,made⟩ := h
      exact add (add (array_growth made.allocated) (creation made.left.2.1).2)
        (creation made.right.2.1).2

theorem run_growth (h : Run strict env r a q i w t scriptBody) :
    Growth w t (objects scriptBody) (symbols scriptBody) := by
  cases scriptBody with
  | once => exact success_growth h
  | again =>
    obtain ⟨_,_,left,_,_,_,caught⟩ := h
    exact add (success_growth left) (exception caught)
  | spread => exact twice_growth h
  | values xs =>
    obtain ⟨_,_,made,loop⟩ := h
    have series := walk_growth (fun ⟨_,_,yes⟩ => success_growth yes) loop
    rw [List.length_map] at series
    exact add (array_growth made) series
  | bad f rows =>
    obtain ⟨_,_,_,made,loop⟩ := h
    obtain ⟨size,ext⟩ := literal_growth made
    have series := tuple_growth (fun h => exception h.2.2.2.2.2) loop
    rw [← size] at series
    exact add ext series

def allocations (p : TemporalCalendarInput.Program) :=
  (if p.route.site.binding.isSome then 1 else 0) + objects p.script

theorem post (h : Executed strict env r a p w t) :
    Growth w t (allocations p) (symbols p.script) := by
  obtain ⟨_,_,setup,_,run,_⟩ := h
  have ext := add (setup_growth setup) (run_growth run)
  rw [Nat.zero_add] at ext
  exact ext

end JsProof.Test262.TemporalCalendarInputComposition
