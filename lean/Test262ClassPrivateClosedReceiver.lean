import Test262ClassPrivateClosedSlots
import ObjectClassDefine

/-!
Object.preventExtensions acts inside the superclass body in one
form, and on the argument before the superclass is called in the other.
The latter allocates the default receiver anyway and then discards it.
The ordinary-object prototype not reached by an operation is abstracted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateClosed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

open Objects.Integrity (ordinary close)
open Classes.Stamp (runBase)

structure Layout where
  cls : Classes.Layout
  fn : ObjectId

def initial (s : Style) : Option (Layout × World) := do
  let (base,h) ← Classes.links Classes.empty none
  let (cls,t) ← Classes.links h (some ⟨base.ctor,base.proto,[]⟩)
  let holder := match s with
    | .inherited => cls.proto
    | .returned => cls.ctor
  let (fn,u) := t.allocate {}
  let (.normal _,w) ← ClassDefinition.install u holder (key "val") (ClassDefinition.method fn)
    | none
  return (⟨cls,fn⟩,w)

def receiver (proto : ObjectId) : Object := {prototype := some proto}

def cap (closed : Bool) (h : World) (i : ObjectId) (o : Object) : World :=
  if closed then h.setNode i (close o) else h

def select (s : Style) (closed : Bool) (h : World) (proto : ObjectId) : ObjectId × World :=
  match s with
  | .inherited =>
    let (id,t) := h.allocate (receiver proto)
    (id,cap closed t id (receiver proto))
  | .returned =>
    let (id,t) := h.allocate {}
    let prepared := cap closed t id {}
    let (_,u) := prepared.allocate (receiver proto)
    (id,u)

def Prevented (closed : Bool) (h : World) (i : ObjectId) (t : World) : Prop :=
  match closed with
  | true => ordinary.prevent h i = some (.normal true,t)
  | false => t = h

inductive Selected (closed : Bool) (h : World) (proto : ObjectId) :
    Style → ObjectId → World → Prop where
  | inherited {i u t} :
      h.allocate (receiver proto) = (i,u) → Prevented closed u i t →
      runBase {heap := t} i none .implicit = some (.normal i,{heap := t}) →
      Selected closed h proto .inherited i t
  | returned {i u v f t} :
      h.allocate {} = (i,u) → Prevented closed u i v →
      v.allocate (receiver proto) = (f,t) → f ≠ i →
      runBase {heap := t} f (some i) .returnsArgument = some (.normal i,{heap := t}) →
      Selected closed h proto .returned i t

variable {h t : World} {i proto : ObjectId} {o : Object} {closed : Bool} {s : Style}

theorem capped (atNode : h.node i = some o) (openAtFirst : o.extensible = true) :
    Prevented closed h i (cap closed h i o) ∧
    ∃ current, (cap closed h i o).node i = some current ∧ current.extensible = !closed := by
  cases closed with
  | false => exact ⟨rfl,o,atNode,openAtFirst⟩
  | true =>
    obtain ⟨operation,found,flag,_⟩ := prevent atNode
    exact ⟨operation,_,found,flag⟩

theorem selected (ok : select s closed h proto = (i,t)) :
    Selected closed h proto s i t ∧ h.node i = none ∧
    ∃ current, t.node i = some current ∧ current.extensible = !closed := by
  cases s with
  | inherited =>
    cases ok
    obtain ⟨operation,node⟩ := capped (closed := closed) (h.node_allocate (receiver proto)) rfl
    exact ⟨.inherited rfl operation rfl,h.allocate_fresh (receiver proto),node⟩
  | returned =>
    cases ok
    obtain ⟨operation,o,node,flag⟩ := capped (closed := closed) (h.node_allocate {}) rfl
    let v := cap closed (h.allocate {}).2 (h.allocate {}).1 {}
    have different : (v.allocate (receiver proto)).1 ≠ (h.allocate {}).1 := by
      intro eq
      have fresh := v.allocate_fresh (receiver proto)
      rw [eq] at fresh
      cases node.symm.trans fresh
    exact ⟨.returned rfl operation rfl different (Classes.Stamp.selects_override _ _ _),
      h.allocate_fresh {},o,Heap.allocate_preserves node (receiver proto),flag⟩
end JsProof.Test262.ClassPrivateClosed
