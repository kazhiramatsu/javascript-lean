import Test262TemporalInlineOptionsCalculation

/-!
Ordinary and arrow literals each allocate an object. An anonymous arrow
has its own length and name. Neither of these keys can satisfy an option
read. Other properties of the two intrinsic prototypes are left arbitrary.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)
open Options (Field)
open GeneratorMeta (key str)

variable {s : Subject} {a : Arguments} {o : Outcome} {b : Bag} {f : Family}
variable {p : Program} {z : Row} {x : Input} {v : Payload} {h : Bool}
variable {S : Type} {r : Realm} {w t u : World S} {i j n : ObjectId}
variable {func k : ObjectId} {form : Form} {fields : List Field}

def free (o : Object) := ∀ field : Field, o.own (key field.name) = none

structure Parents (r : Realm) (func : ObjectId) (w : World S) : Prop where
  base : ∃ o, w.heap.node r.objectProto = some o ∧ o.prototype = none ∧ free o
  arrow : ∃ o, w.heap.node func = some o ∧ o.prototype = some r.objectProto ∧ free o

theorem Parents.keep (pre : Parents r func w) (e : w.extendsHeap t) : Parents r func t := by
  obtain ⟨a,one,rest⟩ := pre.base
  obtain ⟨b,two,more⟩ := pre.arrow
  exact ⟨⟨a,(e.2 _ _ one).1,rest⟩,⟨b,(e.2 _ _ two).1,more⟩⟩

def arrowObject (func : ObjectId) : Object :=
  {prototype := some func,properties := [
    (key "length",.data (.primitive (.number (.ofInt 0))) false false true),
    (key "name",.data (str "") false false true)]}

def object (r : Realm) (func : ObjectId) (form : Form) : Object :=
  if form = .arrow then arrowObject func else {prototype := some r.objectProto}

theorem unrelated (func : ObjectId) : free (arrowObject func) := by
  intro field
  cases field <;> rfl

def Allowed (form : Form) := form = .empty ∨ form = .arrow

structure Supplied (r : Realm) (func : ObjectId) (form : Form)
    (w : World S) (k : ObjectId) (t : World S) : Prop where
  explicit : Allowed form
  fresh : w.heap.node k = none
  id : k = w.heap.nodes.length
  step : t = w.push (object r func form) none
  own : t.heap.node k = some (object r func form)
  ordinary : t.internal k = none
  kept : w.extendsHeap t

theorem supply (r : Realm) (func : ObjectId) (w : World S) (ok : Allowed form) :
    ∃ k t, Supplied r func form w k t := by
  obtain ⟨fresh,node,slot,ex⟩ := World.push_state w (object r func form) none
  exact ⟨_,_,ok,fresh,rfl,rfl,node,slot,ex⟩

end JsProof.Test262.TemporalInlineOptions
