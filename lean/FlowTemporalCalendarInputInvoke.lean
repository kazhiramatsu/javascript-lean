import FlowTemporalCalendarInputClassify
import FlowTemporalInvalidThrow

/-!
A successful dispatch creates a fresh temporal object and reads its
getter. A rejected argument creates the actual error object, checks its
prototype's constructor and compares the caught fault with the test.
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


def invoke (strict : Bool) (global : Object) (r : Realm) (q : Route)
    (i : ObjectId) (arg : V) : Code S Payload :=
  seq (dispatch strict global r q i (q.args arg)) (supplied i q)

theorem invoke_iff : Runs sys (invoke strict global r q i arg) w v t ↔
    Dispatch strict r q i (q.args arg) w ∧ Prepared w i q v ∧ w = t := by
  rw [invoke,seq_iff]
  constructor
  · rintro ⟨_,seen,next⟩
    obtain ⟨ok,rfl⟩ := dispatch_iff.mp seen
    exact ⟨ok,supplied_iff.mp next⟩
  · rintro ⟨got,ok⟩
    exact ⟨_,dispatch_iff.mpr ⟨got,rfl⟩,supplied_iff.mpr ok⟩

def success (strict : Bool) (global : Object) (env : CalendarId.Host)
    (r : Realm) (a : Intrinsics) (q : Route) (i : ObjectId) (x : Text) : Code S Unit :=
  (invoke strict global r q i (text x)).bind fun payload =>
    seq (accept env q.method x) <|
      (make r a q payload).bind fun _ => .done ()

theorem success_iff : Runs sys (success strict global env r a q i x) w () t ↔
    CalendarInput.usesISO q.method x = true ∧ Success strict env r a q i x w t := by
  rw [success,Runs.bind_iff]
  constructor
  · rintro ⟨payload,_,entered,tail⟩
    obtain ⟨got,slot,rfl⟩ := invoke_iff.mp entered
    obtain ⟨_,recognized,rest⟩ := seq_iff.mp tail
    obtain ⟨ok,yes,rfl⟩ := accept_iff.mp recognized
    obtain ⟨j,_,made,done⟩ := Runs.bind_iff.mp rest
    cases done
    exact ⟨ok,got,yes,payload,j,slot,make_iff.mp made⟩
  · rintro ⟨ok,got,yes,payload,j,slot,made⟩
    exact ⟨payload,w,invoke_iff.mpr ⟨got,slot,rfl⟩,seq_iff.mpr
      ⟨w,accept_iff.mpr ⟨ok,yes,rfl⟩,Runs.bind (make_iff.mpr made) .done⟩⟩

def attempt (strict : Bool) (global : Object) (env : CalendarId.Host)
    (r : Realm) (a : Intrinsics) (q : Route) (i : ObjectId) (fault : Fault) (arg : V) :
    Code S Unit :=
  (invoke strict global r q i arg).bind fun _ =>
    (invalid env q.method arg).bind fun actual =>
      seq (TemporalInvalidComposition.catchRange (TemporalTypes.errors r a.errors actual))
        (ensure (decide (actual = fault)))

theorem attempt_iff : Runs sys (attempt strict global env r a q i fault arg) w () t ↔
    Throws strict env r a q i fault arg w t := by
  rw [attempt,Runs.bind_iff]
  constructor
  · rintro ⟨v,_,entered,tail⟩
    obtain ⟨got,slot,rfl⟩ := invoke_iff.mp entered
    obtain ⟨actual,_,tested,rest⟩ := Runs.bind_iff.mp tail
    obtain ⟨no,rfl⟩ := invalid_iff.mp tested
    obtain ⟨_,caught,check⟩ := seq_iff.mp rest
    obtain ⟨same,rfl⟩ := ensure_iff.mp check
    cases of_decide_eq_true same
    exact ⟨got,⟨v,slot⟩,no,TemporalInvalidComposition.catch_iff.mp caught⟩
  · rintro ⟨got,⟨v,slot⟩,no,caught⟩
    exact ⟨v,w,invoke_iff.mpr ⟨got,slot,rfl⟩,Runs.bind (invalid_iff.mpr ⟨no,rfl⟩)
      (seq_iff.mpr ⟨t,TemporalInvalidComposition.catch_iff.mpr caught,
        ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩)⟩

end JsProof.Test262.TemporalCalendarInputComposition
