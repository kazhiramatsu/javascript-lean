import Test262TemporalCalendarInputDefault

/-!
Spread the same exact arguments twice. The explicit and implicit
defaults yield one common payload and two fresh identities. The first
payload is still present after the second construction.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendar (Cell Row Sample)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarInput (usesISO rejected)

variable {S : Type} {r : Realm} {q : Route} {i j : ObjectId} {w u t : World S}
  {a : Intrinsics} {x y : Text} {v : Payload} {strict : Bool} {f : Fault} {env : CalendarId.Host}

open TemporalConstruct (convert)

structure Repeated (strict : Bool) (r : Realm) (a : Intrinsics) (f : Family)
    (l : List Literal) (i : ObjectId) (w z u t : World S) (array one two : ObjectId)
    (v : Payload) : Prop where
  allocated : TemporalTypes.Literal r w (literals l) array z
  first : Spread z array l
  present : Dispatch strict r (.ctor f l []) i (literals l ++ [.undef]) z
  explicit : Input.Valid ⟨f,l ++ [.missing]⟩ v
  left : Result r a (.ctor f l []) z v one u
  again : Spread u array l
  omitted : Dispatch strict r (.ctor f l []) i (literals l) u
  implicit : Input.Valid ⟨f,l⟩ v
  right : Result r a (.ctor f l []) u v two t
  distinct : one ≠ two
  preserved : t.internal one = some v

def Both (strict : Bool) (r : Realm) (a : Intrinsics) (i : ObjectId) (w t : World S) :
    Route → Prop
  | .ctor f l [] => ∃ z u array one two v, Repeated strict r a f l i w z u t array one two v
  | _ => False

theorem repeated (strict : Bool) (h : Context r a q i w) (ok : legal q .spread = true) :
    ∃ t, Both strict r a i w t q ∧ w.extendsHeap t := by
  cases q with
  | instanceCall => cases ok
  | ctor f l d =>
    cases d with
    | cons => cases ok
    | nil =>
      change (decide (l.length ≤ Arrays.maxLength) && (Input.mk f l).evaluate.isSome) = true at ok
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      have small : (literals l).length ≤ Arrays.maxLength := by
        rw [literals,List.length_map]; exact ok.1
      obtain ⟨j,z,arr,items,wz⟩ := TemporalTypes.literal r w small
      have hz := h.more wz
      obtain ⟨v,supplied,fam,valid⟩ := prepare hz
      cases supplied with
      | position index first =>
        obtain ⟨one,u,left,zu⟩ := fresh hz fam valid
        have hu := hz.more zu
        obtain ⟨two,t,right,ut⟩ := fresh hu fam valid
        have defined : ∃ other, (Input.mk f l).evaluate = some other := by
          cases hit : (Input.mk f l).evaluate with
          | none => rw [hit] at ok; cases ok.2
          | some v => exact ⟨_,rfl⟩
        obtain ⟨other,hit⟩ := defined
        have second := TemporalConstruct.valid hit
        have same := first.2.1
        rw [missing_default f l index,second.2.1] at same
        cases Option.some.inj same
        have node := left.2.2.1.2.2.1
        have diff : one ≠ two := by
          intro eq
          have absent := right.2.2.1.2.1
          rw [← eq,node] at absent
          cases absent
        have earlier := (ut.2 _ _ node).2.trans left.2.2.1.2.2.2.1
        exact ⟨_,⟨_,_,_,_,_,_,⟨arr,spread items,dispatch hz strict _,first,left,
          spread (items.later zu),dispatch hu strict _,second,right,diff,earlier⟩⟩,
          World.append wz (World.append zu ut)⟩

end JsProof.Test262.TemporalCalendarInput
