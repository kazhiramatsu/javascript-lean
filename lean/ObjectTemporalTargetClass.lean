import ObjectTemporalTargetInstance
import ObjectBoundProperties

/-!
The default derived class has two distinct prototype links. Its function
inherits from the base constructor and its prototype inherits from the
base prototype. Installation creates both the prototype and constructor
properties with their different attributes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Target
open Values (Number Text)
open ConstructorRealm (protoKey)
variable {S : Type} {w t u : World S} {v : Payload} {base parentId c p i : ObjectId}

def constructorKey := Key.string (BoundProperties.ascii "constructor")

def classObject (base proto : ObjectId) :=
  ({prototype := some base} : Object).put protoKey (.data (.object proto) false false false)

def prototypeObject (proto child : ObjectId) :=
  ({prototype := some proto} : Object).put constructorKey (.data (.object child) true false true)

def grow (w : World S) (base parentId : ObjectId) :=
  let p := w.heap.nodes.length
  let c := p + 1
  let u := w.push (prototypeObject parentId c) none
  u.push (classObject base p) none

structure Class (w : World S) (base parentId c p : ObjectId) (t : World S) : Prop where
  allocated : t = grow w base parentId
  fresh : w.heap.node p = none
  distinct : p ≠ parentId
  subclass : t.heap.node c = some (classObject base p)
  proto : t.heap.node p = some (prototypeObject parentId c)
  inherited : parent t.heap c = some (.normal (some base),t.heap)
  original : w.extendsHeap t

theorem grow_class (base : ObjectId) (w : World S) {o} (live : w.heap.node parentId = some o) :
    ∃ c p t, Class w base parentId c p t := by
  let p := w.heap.nodes.length
  let c := p + 1
  let before := prototypeObject parentId c
  let a := w.push before none
  obtain ⟨fresh,first,_,wa⟩ := World.push_state w before none
  have next : a.heap.nodes.length = c := by
    change (w.heap.nodes ++ [before]).length = w.heap.nodes.length + 1
    rw [List.length_append]; rfl
  obtain ⟨_,last,_,at'⟩ := World.push_state a (classObject base p) none
  rw [next] at last
  have distinct : p ≠ parentId := by
    intro same
    rw [← same] at live
    rw [fresh] at live
    cases live
  exact ⟨c,p,_,rfl,fresh,distinct,last,(at'.2 _ _ first).1,parentOf last rfl,World.append wa at'⟩

def BaseSlot (w : World S) (base parentId : ObjectId) :=
  ∃ o, w.heap.node base = some o ∧
    o.own protoKey = some (.data (.object parentId) false false false)

theorem BaseSlot.kept (a : BaseSlot w base parentId) (ext : w.extendsHeap t) :
    BaseSlot t base parentId := by
  obtain ⟨o,n,slot⟩ := a
  exact ⟨o,(ext.2 _ _ n).1,slot⟩

theorem BaseSlot.read (a : BaseSlot w base parentId) :
    Get plain w.heap base protoKey (.object base) 1 (.normal (.object parentId),w.heap) := by
  obtain ⟨_,node,slot⟩ := a
  exact ⟨_,.own node slot,.data⟩

theorem Class.slot (made : Class w base parentId c p t) : BaseSlot t c p :=
  ⟨_,made.subclass,Object.own_put _ _ _⟩

end JsProof.Objects.Temporal.Target
