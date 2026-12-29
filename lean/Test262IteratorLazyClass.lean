import Test262IteratorLazyMethods

/-! A class declaration executes once before the array loop. A
receiver created outside the loop is shared. A declaration in the
body constructs a new receiver from the same derived prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLazy
open Objects
open GeneratorMeta (key)
open IteratorTrace (Cell Memory)
open IteratorClosure (Field initializeField)

def declare (h : Memory) (field : Option Field) : Option (ObjectId × Memory) := do
  let (cls,t) ← IteratorShape.derive h
  let p ← IteratorShape.readPrototype t cls
  let o ← t.node p
  return (cls,t.setNode p (IteratorClosure.methods o field))

def Declared (h : Memory) (field : Option Field) (cls : ObjectId) (u : Memory) :=
  ∃ t p o, IteratorShape.Derived h cls t ∧
    (∀ calls : Calls Cell, Get calls t cls (key "prototype") (.object cls) t.nodes.length
      (.normal (.object p),t)) ∧ t.node p = some o ∧
    u = t.setNode p (IteratorClosure.methods o field)

theorem declared {h f cls u} (ok : declare h f = some (cls,u)) : Declared h f cls u := by
  obtain ⟨⟨c,t⟩,derives,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,proto,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,node,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨t,p,o,IteratorShape.derived_iff.mp derives,IteratorShape.readPrototype_ok proto,node,rfl⟩

def create (h : Memory) (cls : ObjectId) (f : Option Field) : Option (ObjectId × Memory) := do
  let (i,t) ← IteratorAdapt.instantiate h cls true
  return (i,← initializeField t i f)

def Created (h : Memory) (cls : ObjectId) (f : Option Field) (i : ObjectId) (u : Memory) :=
  ∃ t : Memory, ∃ p,
    (∀ op : Calls Cell, Get op h cls (key "prototype") (.object cls) h.nodes.length
      (.normal (.object p),h)) ∧ h.node i = none ∧
    t.node i = some ({prototype := some p} : Objects.Object) ∧ initializeField t i f = some u

theorem created {h cls f i u} (ok : create h cls f = some (i,u)) : Created h cls f i u := by
  obtain ⟨⟨j,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,init,eq⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨p,get,unused,node⟩ := IteratorAdapt.instantiated made
  cases eq
  exact ⟨t,p,get,unused,node,init⟩

structure Source where
  cls : ObjectId
  shared : Option ObjectId

def setup (h : Memory) (f : Option Field) (shared : Bool) : Option (Source × Memory) := do
  let (cls,t) ← declare h f
  if shared then
    let (i,u) ← create t cls f
    return (⟨cls,some i⟩,u)
  return (⟨cls,none⟩,t)

def Ready (h : Memory) (f : Option Field) (shared : Bool) (s : Source) (u : Memory) :=
  ∃ t, Declared h f s.cls t ∧
    if shared then ∃ i, s.shared = some i ∧ Created t s.cls f i u
    else s.shared = none ∧ u = t

theorem ready {h f shared s u} (ok : setup h f shared = some (s,u)) : Ready h f shared s u := by
  obtain ⟨⟨c,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  cases shared with
  | false => cases rest; exact ⟨_,declared got,rfl,rfl⟩
  | true =>
    obtain ⟨⟨i,w⟩,init,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨t,declared got,i,rfl,created init⟩

def receiver (h : Memory) (f : Option Field) (s : Source) : Option (ObjectId × Memory) :=
  match s.shared with
  | none => create h s.cls f
  | some i => some (i,h)

def Received (h : Memory) (f : Option Field) (s : Source) (i : ObjectId) (u : Memory) :=
  match s.shared with
  | none => Created h s.cls f i u
  | some j => i = j ∧ u = h

theorem received {h f s i u} (ok : receiver h f s = some (i,u)) : Received h f s i u := by
  unfold receiver at ok
  unfold Received
  cases e : s.shared <;> rw [e] at ok
  · exact created ok
  · cases ok; exact ⟨rfl,rfl⟩

end JsProof.Test262.IteratorLazy
