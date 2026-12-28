import Test262TemporalSubclassTrials

/-!
Allocate fresh identities for a helper trial. The auxiliary projects
the function bodies to their only observable operations, constructing
a subclass, returning a value or throwing on access. No accessor is
invoked when an internal slot is read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclass
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open Values (Text)

structure Names where
  id : ObjectId
  fn : ObjectId
  box : ObjectId
  sym : SymbolId

def Names.desc (a : Names) (c : Trial) := c.descriptor a.id a.fn a.box a.sym

def objectFn (r : Realm) (c : Trial) : Object :=
  if c = .staticSubclass ∨ c.derived then {prototype := some r.ctor} else {}

variable {S : Type} {w t : World S} {r : Realm} {p : Request} {c : Trial}

def names (w : World S) : Names :=
  ⟨w.heap.nodes.length,w.heap.nodes.length+1,w.heap.nodes.length+2,w.symbol⟩

def reserve (w : World S) : World S := {w with symbol := w.symbol + 2}

def scaffold (w : World S) (r : Realm) (c : Trial) : World S :=
  let a := names w
  let u := ((reserve w).push {} none).push (objectFn r c) none
  u.push (c.species a.id a.fn a.sym) none

theorem scaffolded (w : World S) (r : Realm) (c : Trial) :
    let a := names w
    let u := scaffold w r c
    w.extendsHeap u ∧ u.heap.node a.id = some {} ∧
    u.heap.node a.fn = some (objectFn r c) ∧ u.heap.node a.box = some (c.species a.id a.fn a.sym) := by
  let e := reserve w
  let a := names w
  let u := e.push {} none
  let v := u.push (objectFn r c) none
  have h₁ := World.push_state e {} none
  have h₂ := World.push_state u (objectFn r c) none
  have h₃ := World.push_state v (c.species a.id a.fn a.sym) none
  have one : a.fn = u.heap.nodes.length := by
    change _ + 1 = (w.heap.nodes ++ [_]).length
    rw [List.length_append]
    rfl
  have two : a.box = v.heap.nodes.length := by
    change _ + 2 = ((w.heap.nodes ++ [_]) ++ [_]).length
    rw [List.length_append,List.length_append]
    rfl
  have same : w.extendsHeap e := ⟨rfl,fun _ _ n => ⟨n,rfl⟩⟩
  refine ⟨World.append same (World.append h₁.2.2.2 (World.append h₂.2.2.2 h₃.2.2.2)),
    (h₃.2.2.2.2 _ _ (h₂.2.2.2.2 _ _ h₁.2.1).1).1,?_,?_⟩
  · rw [one]
    exact (h₃.2.2.2.2 _ _ h₂.2.1).1
  · rw [two]
    exact h₃.2.1

def decorate (u : World S) (r : Realm) (c : Trial) (d : Descriptor) : World S :=
  u.push (c.parent r d) none

def install (u : World S) (r : Realm) (c : Trial) (d : Descriptor) (v : Payload) : World S :=
  (decorate u r c d).push (c.self r u.heap.nodes.length d) (some v)

structure Prepared (u : World S) (r : Realm) (c : Trial) (d : Descriptor) (v : Payload)
    (i : ObjectId) (z : World S) : Prop where
  before : u.extendsHeap z
  parent : z.heap.node u.heap.nodes.length = some (c.parent r d)
  fresh : u.heap.node i = none
  receiver : z.heap.node i = some (c.self r u.heap.nodes.length d)
  data : z.internal i = some v

theorem installed (u : World S) (r : Realm) (c : Trial) (d : Descriptor) (v : Payload) :
    Prepared u r c d v (decorate u r c d).heap.nodes.length (install u r c d v) := by
  have first := World.push_state u (c.parent r d) none
  have second := World.push_state (decorate u r c d) (c.self r u.heap.nodes.length d) (some v)
  refine ⟨World.append first.2.2.2 second.2.2.2,(second.2.2.2.2 _ _ first.2.1).1,?_,
    second.2.1,second.2.2.1⟩
  cases node : u.heap.node (decorate u r c d).heap.nodes.length with
  | none => rfl
  | some o =>
    have h := (first.2.2.2.2 _ _ node).1
    have absurd : (none : Option Object) = some o := second.1.symm.trans h
    cases absurd

end JsProof.Test262.TemporalSubclass
