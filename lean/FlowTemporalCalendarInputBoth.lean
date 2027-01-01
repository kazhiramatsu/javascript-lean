import FlowTemporalCalendarInputSpread

/-!
The two spreads must agree on the payload but allocate different
identities. Inspect the first identity in the state after the second call.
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

def repeated (strict : Bool) (global : Object) (r : Realm) (a : Intrinsics) (i : ObjectId)
    (f : Family) (l : List Literal) : Code S Unit :=
  (array r (literals l)).bind fun j =>
  (applySpread strict global r a f l i j (literals l ++ [.undef]) (l ++ [.missing])).bind fun x =>
  (applySpread strict global r a f l i j (literals l) l).bind fun y =>
    seq (ensure (decide (x.1 = y.1 ∧ x.2 ≠ y.2))) <|
      .read fun t => ensure (decide (t.internal x.2 = some x.1))

theorem repeated_iff : Runs sys (repeated strict global r a i f l) w () t ↔
    Both strict r a i w t (.ctor f l []) := by
  rw [repeated,Runs.bind_iff]
  constructor
  · rintro ⟨j,z,arr,step⟩
    obtain ⟨⟨v,one⟩,u,left,tail⟩ := Runs.bind_iff.mp step
    obtain ⟨⟨y,two⟩,last,right,rest⟩ := Runs.bind_iff.mp tail
    obtain ⟨yes,read⟩ := test_step.mp rest
    obtain ⟨same,distinct⟩ := of_decide_eq_true yes
    change v = y at same
    cases same
    rw [Runs.read_iff,ensure_iff,decide_eq_true_eq] at read
    obtain ⟨slot,rfl⟩ := read
    obtain ⟨first,present,explicit,made⟩ := apply_iff.mp left
    obtain ⟨again,omitted,implicit,other⟩ := apply_iff.mp right
    exact ⟨z,u,j,one,two,v,⟨array_iff.mp arr,first,present,explicit,made,again,omitted,
      implicit,other,distinct,slot⟩⟩
  · rintro ⟨z,u,j,one,two,v,h⟩
    exact ⟨j,z,array_iff.mpr h.allocated,Runs.bind
      (apply_iff.mpr ⟨h.first,h.present,h.explicit,h.left⟩) (Runs.bind
      (apply_iff.mpr ⟨h.again,h.omitted,h.implicit,h.right⟩) (test_step.mpr
      ⟨decide_eq_true ⟨rfl,h.distinct⟩,.read (ensure_iff.mpr ⟨decide_eq_true h.preserved,rfl⟩)⟩))⟩

def both (strict : Bool) (global : Object) (r : Realm) (a : Intrinsics) (i : ObjectId) :
    Route → Code S Unit
  | .ctor f l [] => repeated strict global r a i f l
  | _ => .blocked "spread requires a trailing optional calendar"

theorem both_iff : Runs sys (both strict global r a i q) w () t ↔ Both strict r a i w t q := by
  cases q with
  | instanceCall => exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | ctor f l d =>
    cases d with
    | nil => exact repeated_iff
    | cons => exact ⟨fun h => (by cases h),fun h => by cases h⟩

end JsProof.Test262.TemporalCalendarInputComposition
