import FlowTemporalCalendarInputInvoke
import FlowTemporalCalendarCursor
import FlowTemporalCalendarCells
import FlowTemporalCalendarArgument

/-!
Build and traverse labeled value tuples. Every failed call happens
after both tuple reads. The following tuple is processed in the
post-catch heap.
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


open TemporalCalendarComposition (unpack unpack_iff literal literal_iff walk walk_iff)
variable {rows : List Row} {c : Cell}

def reject (strict : Bool) (global : Object) (env : CalendarId.Host)
    (r : Realm) (a : Intrinsics) (q : Route) (i : ObjectId) (f : Fault) (c : Cell) : Code S Unit :=
  seq (ensure c.row.label.isSome) <|
    seq (unpack c.value c.row.label c.element) <|
      attempt strict global env r a q i f c.value

theorem reject_iff : Runs sys (reject strict global env r a q i fault c) w () t ↔
    Each strict env r a q i fault c w t := by
  rw [reject,test_step,seq_iff,Each]
  constructor
  · rintro ⟨label,_,pair,tail⟩
    obtain ⟨reads,rfl⟩ := unpack_iff.mp pair
    exact ⟨label,reads,attempt_iff.mp tail⟩
  · rintro ⟨label,readable,attempted⟩
    exact ⟨label,w,unpack_iff.mpr ⟨readable,rfl⟩,attempt_iff.mpr attempted⟩

def failures (strict : Bool) (global : Object) (env : CalendarId.Host)
    (r : Realm) (a : Intrinsics) (q : Route) (i : ObjectId) (f : Fault)
    (rows : List Row) : Code S Unit :=
  (literal r rows).bind fun data =>
    walk true (reject strict global env r a q i f) data.1 data.2.length 0 data.2

theorem failures_iff : Runs sys (failures strict global env r a q i fault rows) w () t ↔
    Rejections strict env r a q i fault rows w t := by
  have act : TemporalTables.Implements (S:=S) (reject strict global env r a q i fault)
      (Each strict env r a q i fault) := reject_iff
  rw [failures,Runs.bind_iff]
  constructor
  · rintro ⟨⟨j,cells⟩,u,material,loop⟩
    exact ⟨cells,j,u,literal_iff.mp material,(walk_iff act).mp loop⟩
  · rintro ⟨cells,j,u,material,loop⟩
    exact ⟨(j,cells),u,literal_iff.mpr material,(walk_iff act).mpr loop⟩

end JsProof.Test262.TemporalCalendarInputComposition
