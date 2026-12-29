import Test262DynamicMetadataRealm

/-! The helper calls evaluate Function() afresh in left-to-right order.
Successful deletion affects only the fourth function. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicMetadata
open Objects
open FunctionInstance (Store invoke)
open DynamicFunction (base dynamicId constructorDesc lengthDesc)
open BoundInvocation (key)
open DescriptorScripts (root prototypeKey V)

def field := key "name"
def anonymous : V := .primitive (.text (Assignments.ascii "anonymous"))
def attempt : V := .primitive (.text (Assignments.ascii "unlikelyValue"))

def body (p : ObjectId) : Object :=
  { prototype := some FunctionGate.proto
    properties := [(Assign.lengthKey,lengthDesc code.formals.length),
      (field,.data anonymous false false true),
      (prototypeKey,.data (.object p) true false false)] }

def instanceProto (h : Store) : Object :=
  { prototype := some root
    properties := [(key "constructor",constructorDesc (h.nodes.length + 1))] }

def alloc (h : Store) : ObjectId × Store :=
  let (p,t) := h.allocate (instanceProto h)
  FunctionInstance.fresh t .factory (body p)

theorem first : alloc base = (dynamicId,initial) := rfl

theorem installed (h : Store) :
    (alloc h).2.node (alloc h).1 = some (body h.nodes.length) :=
  Heap.node_allocate (h.allocate (instanceProto h)).2 _

theorem preserves {h : Store} {i : ObjectId} {o : Object} (seen : h.node i = some o) :
    (alloc h).2.node i = some o :=
  Heap.allocate_preserves (Heap.allocate_preserves seen (instanceProto h)) (body h.nodes.length)

theorem fresh {h : Store} {i : ObjectId} {o : Object} (seen : h.node i = some o) :
    i ≠ (alloc h).1 := by
  intro same
  have occupied := Heap.allocate_preserves seen (instanceProto h)
  rw [same] at occupied
  have bad := (Heap.allocate_fresh (h.allocate (instanceProto h)).2
    (body h.nodes.length)).symm.trans occupied
  cases bad

theorem own (p : ObjectId) :
    (body p).own field = some (.data anonymous false false true) := rfl

theorem value_read (h : Store) :
    Get invoke (alloc h).2 (alloc h).1 field (.object (alloc h).1)
      1 (.normal anonymous,(alloc h).2) :=
  ⟨_,.own (installed h) (own _),.data⟩

theorem hidden (h : Store) : ¬ Properties.Enumerates (alloc h).2 (alloc h).1 field :=
  Properties.hidden (installed h) (own _)

theorem readonly_name (h : Store) :
    Properties.WriteProbe invoke (alloc h).2 (alloc h).1 field
      anonymous attempt false (alloc h).2 :=
  ⟨(alloc h).2,anonymous,⟨_,.own (installed h) (own _),.readonly⟩,
    value_read h,rfl,.inr ⟨rfl,rfl⟩⟩

def erased (h : Store) :=
  (alloc h).2.setNode (alloc h).1 ((body h.nodes.length).erase field)

theorem configurable (h : Store) :
    Properties.delete (alloc h).2 (alloc h).1 field = some (.normal true,erased h) ∧
    (erased h).node (alloc h).1 = some ((body h.nodes.length).erase field) ∧
    ((body h.nodes.length).erase field).own field = none :=
  Properties.delete_present (installed h) (own _) rfl

def second := alloc initial
def third := alloc second.2
def fourth := alloc third.2

theorem separate : dynamicId < second.1 ∧ second.1 < third.1 ∧ third.1 < fourth.1 := by
  decide

theorem deletion_local :
    (erased third.2).node dynamicId = initial.node dynamicId ∧
    (erased third.2).node second.1 = second.2.node second.1 ∧
    (erased third.2).node third.1 = third.2.node third.1 :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.DynamicMetadata
