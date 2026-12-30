import Test262RegExpResultProbeRealm
import ObjectDefineProperty

/-! A descriptor literal with one method called set. Its zero-parameter
body increments the captured counter. An inherited ordinary assignment
would execute it with the child as receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpResultProbe
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpIterator (functionPrototype)
open StringScripts (bump incremented)

def setter (h : World) := h.nodes.length + 1

def descriptor (h : World) := proto 0 [(key "set",.fresh (.object (setter h)))]

def reserve (h : World) :=
  ((h.allocate (descriptor h)).2.allocate (proto functionPrototype)).2

theorem reserved (h : World) :
    h.node h.nodes.length = none ∧
    (reserve h).node h.nodes.length = some (descriptor h) ∧
    (reserve h).node (setter h) = some (proto functionPrototype) := by
  let a := (h.allocate (descriptor h)).2
  have size : a.nodes.length = setter h := by
    change (h.nodes ++ [descriptor h]).length = _
    rw [List.length_append];rfl
  refine ⟨h.allocate_fresh (descriptor h),
    Heap.allocate_preserves (h.node_allocate (descriptor h)) (proto functionPrototype),?_⟩
  rw [← size]
  exact a.node_allocate _

def calls (id : ObjectId) (name : String) : Calls State := fun fn _ _ h =>
  if fn = id then
    match bump (some name) h with
    | some t => (.normal .undef,t)
    | none => (.typeError,h)
  else StringScripts.raiseError h

theorem inherited_assignment {h : World} {id : ObjectId} (node : h.node j = some child)
    (absent : child.own k = none) (parent : child.prototype = some i)
    (found : h.node i = some protoObj)
    (own : protoObj.own k = some (.accessor none (some id) false false))
    (ready : bump (some name) h = some t) :
    Objects.Set (calls id name) h j k v (.object j) 2 (.normal true,t) ∧
    t.extra.ticks = name :: h.extra.ticks ∧ t.nodes = h.nodes := by
  refine ⟨⟨_,.parent node absent parent (.own found own),?_⟩,incremented ready⟩
  have call : calls id name id (.object j) [v] h = (.normal .undef,t) := by
    rw [calls,ite_eq_left rfl,ready]
  have hit := Write.setter (call := calls id name) (h := h) (k := k)
    (v := v) (this := .object j) (g := none) (s := id) (e := false) (c := false)
  rw [call] at hit
  exact hit

end JsProof.Test262.RegExpResultProbe
