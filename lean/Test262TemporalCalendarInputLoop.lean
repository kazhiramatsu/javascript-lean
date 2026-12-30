import Test262TemporalCalendarInputCall

/-!
Evaluate the two-element array literals in source order. Preserve both
indexed reads through later allocations, including those of exceptions
from preceding iterations, and read length again on iterator exhaustion.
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

open TemporalCalendar (Make Open Evaluate Built Readable Available)
variable {rows : List Row} {xs : List Text}

def Evidence (env : CalendarId.Host) (q : Route) (f : Fault) (w : World S) (c : Cell) :=
  c.row.label.isSome = true ∧ Readable w c ∧ Invalid env q.method w c.value f

theorem evaluate (env : CalendarId.Host) (r : Realm) (w : World S)
    (ok : ∀ row, row ∈ rows → fails q.method f row = true) :
    ∃ cells t, Evaluate r w rows cells t ∧ cells.length = rows.length ∧ w.extendsHeap t ∧
      ∀ c, c ∈ cells → ∀ z, t.extendsHeap z → Evidence env q f z c := by
  induction rows generalizing w with
  | nil => exact ⟨_,_,.empty,rfl,World.unchanged _,fun _ h => by cases h⟩
  | cons row rows ih =>
    obtain ⟨v,u,first,wu⟩ := TemporalCalendar.make r w row.sample
    obtain ⟨x,z,pair,read,uz⟩ := TemporalCalendar.wrap r u v row.label
    obtain ⟨cs,t,rest,size,zt,other⟩ := ih z (fun c mem => ok c (.tail _ mem))
    refine ⟨_,_,.cons first pair rest,congrArg Nat.succ size,World.append wu (World.append uz zt),?_⟩
    intro c mem y ty
    cases mem with
    | head =>
      have e := World.append zt ty
      have good := ok row (.head _)
      exact ⟨((Bool.and_eq_true _ _).mp good).1,read _ e,(invalid env first good).later (World.append uz e)⟩
    | tail _ sub => exact other c sub y ty

def Each (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics) (q : Route)
    (i : ObjectId) (f : Fault) (c : Cell) (w t : World S) :=
  c.row.label.isSome = true ∧ Readable w c ∧ Throws strict env r a q i f c.value w t

def Rejections (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics) (q : Route)
    (i : ObjectId) (f : Fault) (rows : List Row) (w t : World S) :=
  ∃ cs j u, Built r w rows cs j u ∧
    TemporalCalendar.Walk true (Each strict env r a q i f) j cs.length u 0 cs t

theorem rejections (strict : Bool) (env : CalendarId.Host) (h : Context r a q i w)
    (ok : legal q (.bad f rows) = true) :
    ∃ t, Rejections strict env r a q i f rows w t ∧ w.extendsHeap t := by
  rw [legal,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨cs,u,ev,size,wu,data⟩ := evaluate env r w (q := q) ((Values.checked_all _ _).mp ok.2)
  have small : (cs.map Cell.element).length ≤ Arrays.maxLength := by
    rw [List.length_map,size]; exact ok.1.2
  obtain ⟨j,z,arr,avail,uz⟩ := TemporalTypes.literal r u small
  have steps : TemporalInfinity.Along (Each strict env r a q i f) cs z := by
    intro c mem y zy
    have uy := World.append uz zy
    obtain ⟨label,read,no⟩ := data c mem y uy
    obtain ⟨_,raised,e⟩ := throws strict (h.more (World.append wu uy)) no
    exact ⟨_,⟨label,read,raised⟩,e⟩
  rw [List.length_map] at avail
  obtain ⟨t,walk,zt⟩ := TemporalCalendar.walk true steps avail
  exact ⟨_,⟨cs,j,z,⟨_,ev,arr⟩,walk⟩,World.append wu (World.append uz zt)⟩

end JsProof.Test262.TemporalCalendarInput
