import Test262TemporalRelativeShape
import Test262TemporalWrong

/-!
Provide PlainDate and ZonedDateTime together, with separate constructor and prototype objects. Each prototype has an actual throwing day accessor when accessed without the corresponding internal slot. Neither constructor has calendar fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Bound Call)
open TemporalWrong (Library Blank Prototype Make Sample Row)
open GeneratorMeta (V key ascii)
open Like (Target)
variable {S : Type} {w t v z : World S} {i j k fn g : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

structure Scope (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (a : Action) (w : World S) : Prop where
  initial : Installed r e fn a w
  plain : ∃ ctor get, Library w r .date ctor get
  zoned : ∃ ctor get, Library w r .zonedDateTime ctor get

theorem Scope.keep (h : Scope r e fn a w) (ext : w.extendsHeap t) : Scope r e fn a t := by
  obtain ⟨i,p,one⟩ := h.plain
  obtain ⟨j,q,two⟩ := h.zoned
  exact ⟨h.initial.keep ext,⟨i,p,one.later ext⟩,⟨j,q,two.later ext⟩⟩

namespace Example

open TemporalInvalid.Example (box ctor)

def prototype : Family → ObjectId
  | .date => 13
  | .zonedDateTime => 16
  | _ => 4

def realm : Realm :=
  ⟨⟨0,1,10,3,prototype,5,fun i => [3,5,7,9,11,12,14,15,17,18].contains i⟩,6,7⟩

def root : Object :=
  let obj := box "Duration" 3
  let obj := obj.put (key "PlainDate") (.data (.object 12) true false true)
  obj.put (key "ZonedDateTime") (.data (.object 15) true false true)

def getters (f : ObjectId) : Object :=
  ({prototype := some 1} : Object).put Part.day.key (TemporalWrong.descriptor f)

-- Keep PlainDate.from available together with the prototype getter.
def dateOwner : Object :=
  (TemporalBuiltin.Example.owner 13).put (key "from") (.data (.object 18) true false true)

def world (s : Site) : World Unit :=
  ⟨⟨[root,{}, {},ctor s,box s.op.name 5,{},box "constructor" 7,{},
      box "constructor" 9,{},{prototype := some 1},{prototype := some 1},
      dateOwner,getters 14,{},
      TemporalBuiltin.Example.owner 16,getters 17,{},{}],()⟩,fun _ => none,0⟩

theorem blank (s : Site) (i n : ObjectId)
    (hit : (world s).heap.node i = some (TemporalBuiltin.Example.owner n)) :
    Blank (world s) i := by
  refine ⟨⟨_,hit⟩,rfl,?_⟩
  intro k
  refine ⟨2,.parent hit ?_ (show (TemporalBuiltin.Example.owner n).prototype = some 2 from rfl)
    (.missing (show (world s).heap.node 2 = some {} from rfl) rfl rfl)⟩
  unfold TemporalBuiltin.Example.owner
  rw [Object.own_put_other _ (TemporalWrong.Example.notProto k)]
  rfl

theorem blankDate (s : Site) : Blank (world s) 12 := by
  have hit : (world s).heap.node 12 = some dateOwner := rfl
  refine ⟨⟨_,hit⟩,rfl,?_⟩
  intro k
  refine ⟨2,.parent hit ?_ (show dateOwner.prototype = some 2 from rfl)
    (.missing (show (world s).heap.node 2 = some {} from rfl) rfl rfl)⟩
  have apart : k.key ≠ key "from" := by
    intro eq
    have known := TemporalTypes.named_key k
    rw [eq] at known
    cases known
  rw [dateOwner,Object.own_put_other _ apart,TemporalBuiltin.Example.owner,
    Object.own_put_other _ (TemporalWrong.Example.notProto k)]
  rfl

theorem getter (s : Site) (i g : ObjectId) (t : Target) (day : TemporalWrong.first t = .day)
    (lead : TemporalWrong.leading t = [.calendar])
    (hit : (world s).heap.node i = some (getters g)) : Prototype (world s) t i g := by
  refine ⟨rfl,?_,?_⟩
  · intro k member
    rw [lead,List.mem_singleton] at member
    subst k
    refine ⟨2,.parent hit ?_ (show (getters g).prototype = some 1 from rfl)
      (.missing (show (world s).heap.node 1 = some {} from rfl) rfl rfl)⟩
    rw [getters,Object.own_put_other _ (TemporalTypes.apart (by decide : Part.calendar ≠ .day))]
    rfl
  · rw [day]
    exact ⟨_,hit,Object.own_put _ _ _⟩

end Example

end JsProof.Test262.TemporalRelativeCalendar
