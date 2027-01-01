import FlowTemporalCalendarInputInvoke
import FlowTemporalFutureSegment

/-!
Values are obtained through the live indexed reads. Each successful
calendar conversion immediately allocates and inspects its result before
the next read.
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


open TemporalTypesComposition (array array_iff)
variable {xs : List Text}

def visit (strict : Bool) (global : Object) (env : CalendarId.Host)
    (r : Realm) (a : Intrinsics) (q : Route) (i : ObjectId) : V → Code S Unit
  | .primitive (.text s) => success strict global env r a q i s
  | _ => .blocked "expected a calendar name"

theorem visit_iff (ok : validText q.method arg = true) :
    Runs sys (visit strict global env r a q i arg) w () t ↔ Visit strict env r a q i arg w t := by
  have only : ∃ x, arg = text x := by
    cases arg with
    | primitive d => cases d with
      | text s => exact ⟨s,rfl⟩
      | _ => cases ok
    | _ => cases ok
  obtain ⟨x,rfl⟩ := only
  constructor
  · intro done
    exact ⟨x,rfl,(success_iff.mp done).2⟩
  · rintro ⟨y,eq,ran⟩
    cases eq
    exact success_iff.mpr ⟨ok,ran⟩

def results (strict : Bool) (global : Object) (env : CalendarId.Host)
    (r : Realm) (a : Intrinsics) (q : Route) (i : ObjectId) (xs : List Text) : Code S Unit :=
  (array r (xs.map text)).bind fun j =>
    TemporalFutureComposition.walk (visit strict global env r a q i) j xs.length 0 (xs.map text)

theorem inputs_valid (ok : xs.all (CalendarInput.usesISO q.method) = true) :
    ∀ v ∈ xs.map text, validText q.method v = true := by
  induction xs with
  | nil => intro _ bad; cases bad
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro v here
    cases here with
    | head => exact ok.1
    | tail _ rest => exact ih ok.2 v rest

theorem results_iff (ok : xs.all (CalendarInput.usesISO q.method) = true) :
    Runs sys (results strict global env r a q i xs) w () t ↔ Results strict env r a q i xs w t := by
  have each {j : Nat} {u : World S} :
      Runs sys (TemporalFutureComposition.walk (visit strict global env r a q i) j xs.length 0
        (xs.map text)) u () t ↔ TemporalTypes.Walk (Visit strict env r a q i) j xs.length
          u 0 (xs.map text) t :=
    TemporalFutureComposition.walk_iff fun v mem => visit_iff (inputs_valid ok v mem)
  rw [results,Runs.bind_iff,Results]
  exact exists_congr fun _ => exists_congr fun _ => and_congr array_iff each

end JsProof.Test262.TemporalCalendarInputComposition
