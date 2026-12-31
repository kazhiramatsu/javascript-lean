import Test262TemporalCalendarOrderCreate

/-!
Obtain the named or inline reference while evaluating the third argument. Prove that the own relativeTo field still yields this initialized PlainDate after the two duration copies.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration)
open TemporalRound (Point Held Created)
open TemporalDurationOrder (Names Agrees Expect find realmKey)
open TemporalPrecision (Bag Seen)
open CalendarOrder (compareAt Compared)
open GeneratorMeta (V key ascii unpack)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {day : Date} {x : String} {s : Text}
variable {bound : Option Date} {varId : Option ObjectId}
  {ref : Reference} {table : Names Duration} {env : Names ObjectId}

inductive Obtained (strict : Bool) (r : Realm) (w : World S) (varId : Option ObjectId) (p : Date) :
    Reference → ObjectId → World S → Prop where
  | localDate {i : ObjectId} : varId = some i → Held r w (datePoint p) i →
      Obtained strict r w varId p .localDate i w
  | inline {src : Source} {i : ObjectId} {t : World S} : Built strict r w src p i t →
      Obtained strict r w varId p (.inline src) i t

theorem source (strict : Bool) (h : Ready r e fn w) (set : Available r w bound varId)
    (ok : ref.evaluate bound = some day) :
    ∃ i t, Obtained strict r w varId day ref i t ∧ Held r t (datePoint day) i ∧ w.extendsHeap t := by
  cases ref with
  | localDate =>
    change bound = some day at ok
    subst bound
    cases varId with
    | none => cases set
    | some k => exact ⟨_,_,.localDate rfl set,set,World.unchanged _⟩
  | inline src =>
    obtain ⟨i,t,made,wt⟩ := build (src := src) strict h ok
    exact ⟨i,t,.inline made,made.held,wt⟩

def options (id : ObjectId) : Bag := .literal [(.relativeTo,.object id)]

structure Argument (strict : Bool) (r : Realm) (fn : ObjectId) (varId : Option ObjectId)
    (ref : Reference) (p : Date) (w t : World S) (k opt : ObjectId) : Prop where
  result : ∃ u, Obtained strict r w varId p ref k u ∧ u.heap.node opt = none ∧
    opt = u.heap.nodes.length ∧ t = u.push ((options k).object r fn) none

structure Access (r : Realm) (w : World S) (p : Date) (k opt : ObjectId) : Prop where
  read : Seen w opt (options k) .relativeTo
  value : (options k).lookup .relativeTo = .object k
  date : Held r w (datePoint p) k

theorem argument (strict : Bool) (h : Ready r e fn w) (set : Available r w bound varId)
    (ok : ref.evaluate bound = some day) :
    ∃ t k opt, Argument strict r fn varId ref day w t k opt ∧ w.extendsHeap t ∧
      ∀ v, t.extendsHeap v → Access r v day k opt := by
  obtain ⟨k,u,got,held,wu⟩ := source strict h set ok
  obtain ⟨fresh,node,_,ut⟩ := World.push_state u ((options k).object r fn) none
  have wt := World.append wu ut
  refine ⟨_,k,_,⟨u,got,fresh,rfl,rfl⟩,wt,?_⟩
  intro v tv
  have home := (h.keep (World.append wt tv)).base.initial.home
  exact ⟨TemporalPrecision.visible home.clean (tv.2 _ _ node).1 _,rfl,
    held.more (World.append ut tv)⟩

end JsProof.Test262.TemporalCalendarOrder
