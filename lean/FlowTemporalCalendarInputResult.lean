import FlowTemporalCalendarInputDispatch
import FlowTemporalFieldsBag

/-!
Allocation creates a Temporal instance with the supplied slots. Lookup
of calendarId must hit the specified getter on the actual receiver and
the internal calendar slot must contain the ISO identifier.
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


def observe (a : Intrinsics) (i : ObjectId) : Code S Unit :=
  (getter 2 i (key "calendarId")).bind fun g =>
    seq (ensure (decide (g = a.getter))) <|
    .read fun t => ensure (decide (TemporalSlot.lookup t i = some ISO.isoId))

theorem observe_iff : Runs sys (observe a i) w () t ↔ ID w a i ∧ w = t := by
  rw [observe,Runs.bind_iff]
  constructor
  · rintro ⟨g,u,hit,rest⟩
    obtain ⟨read,rfl⟩ := getter_iff.mp hit
    obtain ⟨eq,tail⟩ := test_step.mp rest
    have same := of_decide_eq_true eq
    subst g
    rw [Runs.read_iff,ensure_iff] at tail
    obtain ⟨slot,rfl⟩ := tail
    exact ⟨⟨of_decide_eq_true slot,read⟩,rfl⟩
  · rintro ⟨⟨slot,read⟩,rfl⟩
    exact ⟨a.getter,w,getter_iff.mpr ⟨read,rfl⟩,test_step.mpr
      ⟨decide_eq_true rfl,Runs.read_iff.mpr (ensure_iff.mpr ⟨decide_eq_true slot,rfl⟩)⟩⟩

def make (r : Realm) (a : Intrinsics) (q : Route) (v : Payload) : Code S ObjectId :=
  seq (ensure (decide (v.family = q.site.family))) <|
    (TemporalFields.create r.prototype v).bind fun j =>
      seq (observe a j) (.done j)

theorem make_iff : Runs sys (make r a q v) w j t ↔ TemporalCalendarInput.Result r a q w v j t := by
  rw [make,test_step,decide_eq_true_eq,Runs.bind_iff]
  constructor
  · rintro ⟨fam,k,u,made,rest⟩
    obtain ⟨_,check,done⟩ := seq_iff.mp rest
    cases done
    obtain ⟨id,rfl⟩ := observe_iff.mp check
    obtain ⟨hit,ok⟩ := TemporalFields.create_iff.mp made
    exact ⟨fam,hit,ok,id⟩
  · rintro ⟨fam,hit,made,id⟩
    exact ⟨fam,j,t,TemporalFields.create_iff.mpr ⟨hit,made⟩,
      seq_iff.mpr ⟨t,observe_iff.mpr ⟨id,rfl⟩,.done⟩⟩

end JsProof.Test262.TemporalCalendarInputComposition
