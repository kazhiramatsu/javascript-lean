import FlowTemporalFutureGetter
import Test262TemporalCalendarInput
import FlowTemporalAccessorInput

/-!
Use the route's actual constructor position, or check the bound
receiver before obtaining its slots. Normalized arguments are interpreted
with the profile's full Exact literal domain.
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


def receiver (q : Route) (i : ObjectId) (args : List V) : Code S Unit :=
  if q.method then gate q.site.family i args else .done ()

theorem receiver_iff : Runs sys (receiver q i args) w () t ↔
    (q.method = true → Enters w q.site.family i args) ∧ w = t := by
  unfold receiver
  cases q.method with
  | true =>
    rw [ite_eq_left rfl,gate_iff]
    exact ⟨fun ⟨ok,eq⟩ => ⟨fun _ => ok,eq⟩,fun ⟨ok,eq⟩ => ⟨ok rfl,eq⟩⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact ⟨fun run => by cases run;exact ⟨fun bad => False.elim (Bool.false_ne_true bad),rfl⟩,
      fun ⟨_,eq⟩ => by cases eq;exact .done⟩

def dispatch (strict : Bool) (global : Object) (r : Realm) (q : Route)
    (i : ObjectId) (args : List V) : Code S Unit :=
  seq (resolve strict global r q.site i) (receiver q i args)

theorem dispatch_iff : Runs sys (dispatch strict global r q i args) w () t ↔
    Dispatch strict r q i args w ∧ w = t := by
  rw [dispatch,seq_iff]
  constructor
  · rintro ⟨_,read,gate⟩
    obtain ⟨got,rfl⟩ := resolve_iff.mp read
    obtain ⟨ok,rfl⟩ := receiver_iff.mp gate
    exact ⟨⟨got,ok⟩,rfl⟩
  · rintro ⟨⟨got,ok⟩,rfl⟩
    exact ⟨w,resolve_iff.mpr ⟨got,rfl⟩,receiver_iff.mpr ⟨ok,rfl⟩⟩

def supplied (i : ObjectId) : Route → Code S Payload
  | .ctor f l d =>
    seq (ensure (decide (calendarIndex f = some l.length))) <|
      pick (TemporalAccessorComposition.construct ⟨f,l ++ .missing::d⟩)
  | .instanceCall _ => .read fun w => pick (w.internal i)

theorem supplied_iff : Runs sys (supplied i q) w v t ↔ Prepared w i q v ∧ w = t := by
  cases q with
  | ctor f l d =>
    rw [supplied,test_step,decide_eq_true_eq,pick_iff,TemporalAccessorComposition.construct_iff]
    constructor
    · exact fun ⟨ix,ok,eq⟩ => ⟨.position ix ok,eq⟩
    · rintro ⟨h,rfl⟩
      cases h with
      | position ix ok => exact ⟨ix,ok,rfl⟩
  | instanceCall =>
    rw [supplied,Runs.read_iff,pick_iff]
    constructor
    · exact fun ⟨ok,eq⟩ => ⟨.receiver ok,eq⟩
    · rintro ⟨h,rfl⟩
      cases h with
      | receiver ok => exact ⟨ok,rfl⟩

end JsProof.Test262.TemporalCalendarInputComposition
