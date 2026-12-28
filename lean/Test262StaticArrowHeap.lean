import Test262StaticArrowScope
import Test262GeneratorMetaRealm

/-!
An ordinary default base class creates a prototype, a constructor and a synthetic home-bound static initializer. The initializer creates one ordinary arrow with lexical this. The outer Script binding is exposed only after execution. The arrow has no own prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StaticArrow
open JsProof.Objects (Heap Object)
open GeneratorMeta (key fn hidden link num objectProto functionProto)

def shell : Object := {prototype := some objectProto}
def proto (ctor : Nat) : Object :=
  shell.put (key "constructor") (.data (.object ctor) true false true)
def constructorObject (p : Nat) := fn functionProto "C" 0 [link p false]
def blockFunction : Object := {prototype := some functionProto,properties := [hidden "length" (num 0)]}
def arrowObject := fn functionProto "" 0

structure Layout (S : Type) where
  heap : Heap S
  parent : Nat
  ctor : Nat

variable {S : Type}

def attach (h : Heap S) : Layout S :=
  let (p,h₁) := h.allocate shell
  let (c,h₂) := h₁.allocate (constructorObject p)
  ⟨h₂.setNode p (proto c),p,c⟩

theorem links (h : Heap S) :
    let pair := attach h
    pair.parent ≠ pair.ctor ∧
    pair.heap.node pair.parent = some (proto pair.ctor) ∧
    pair.heap.node pair.ctor = some (constructorObject pair.parent) := by
  let pr := h.allocate shell
  let ctor := pr.2.allocate (constructorObject pr.1)
  have existing : pr.2.node pr.1 = some shell := h.node_allocate _
  have missing : pr.2.node ctor.1 = none := pr.2.allocate_fresh _
  have ne : pr.1 ≠ ctor.1 := by
    intro eq
    rw [eq,missing] at existing
    cases existing
  have old := Heap.allocate_preserves existing (constructorObject pr.1)
  refine ⟨ne,Heap.node_setNode old _,?_⟩
  change (ctor.2.setNode pr.1 (proto ctor.1)).node ctor.1 = _
  rw [Heap.node_setNode_other _ (Ne.symm ne)]
  exact pr.2.node_allocate _

theorem descriptor (c p : Nat) :
    (proto c).own (key "constructor") = some (.data (.object c) true false true) ∧
    (constructorObject p).own (key "prototype") = some (.data (.object p) false false false) ∧
    arrowObject.own (key "prototype") = none := ⟨rfl,rfl,rfl⟩

theorem attach_preserves {h : Heap S} {i o} (prior : h.node i = some o) :
    (attach h).heap.node i = some o := by
  let p := h.allocate shell
  let c := p.2.allocate (constructorObject p.1)
  have ne : i ≠ p.1 := by
    intro eq
    have fresh : h.node p.1 = none := h.allocate_fresh _
    rw [eq,fresh] at prior
    cases prior
  change (c.2.setNode p.1 (proto c.1)).node i = _
  rw [Heap.node_setNode_other _ ne]
  exact Heap.allocate_preserves (Heap.allocate_preserves prior _) _

structure Static (S : Type) where
  classInfo : Layout S
  heap : Heap S
  id : Nat

def prepare (h : Heap S) : Static S :=
  let c := attach h
  let (i,t) := c.heap.allocate blockFunction
  ⟨c,t,i⟩

structure Closure (S : Type) where
  heap : Heap S
  id : Nat
  lexicalThis : Nat
  privateEnvOwner : Nat
  body : Binding

def create (s : Static S) (b : Binding) : Closure S :=
  let (i,t) := s.heap.allocate arrowObject
  ⟨t,i,s.classInfo.ctor,s.classInfo.ctor,b⟩

theorem graph (h : Heap S) (b : Binding) :
    let s := prepare h
    let f := create s b
    f.heap.node s.classInfo.parent = some (proto s.classInfo.ctor) ∧
    f.heap.node s.classInfo.ctor = some (constructorObject s.classInfo.parent) ∧
    f.heap.node s.id = some blockFunction ∧
    f.heap.node f.id = some arrowObject ∧
    s.heap.node f.id = none ∧
    f.lexicalThis = s.classInfo.ctor ∧ f.privateEnvOwner = s.classInfo.ctor ∧
    f.body = b := by
  obtain ⟨_,parent,ctor⟩ := links h
  exact ⟨Heap.allocate_preserves (Heap.allocate_preserves parent _) _,
    Heap.allocate_preserves (Heap.allocate_preserves ctor _) _,
    Heap.allocate_preserves (Heap.node_allocate _ _) _,Heap.node_allocate _ _,
    Heap.allocate_fresh (prepare h).heap arrowObject,rfl,rfl,rfl⟩

theorem prior_unchanged {h : Heap S} {i o} (old : h.node i = some o) (b : Binding) :
    (create (prepare h) b).heap.node i = some o :=
  Heap.allocate_preserves (Heap.allocate_preserves (attach_preserves old) _) _

end JsProof.Test262.StaticArrow
