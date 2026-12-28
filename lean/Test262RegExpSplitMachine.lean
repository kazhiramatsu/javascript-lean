import Test262RegExpSplitLast

/-! Allocate a splitter, its optional cursor setter and getter and
then exec. The dispatch addresses used below are verified against
the identities produced by allocation. No identifier relies on a
particular initial heap size. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitDynamic
open Objects
open StringScripts (World proto)
open RegExpExec (lastKey execKey)

structure Machine where
  set : Option Setter
  get : Option Getter
  body : Body
  deriving Lean.ToExpr

def Machine.writeId (b : Machine) (i : ObjectId) := b.set.map fun _ => i+1
def Machine.next (b : Machine) (i : ObjectId) := if b.set.isSome then i+2 else i+1
def Machine.readId (b : Machine) (i : ObjectId) := b.get.map fun _ => b.next i
def Machine.exec (b : Machine) (i : ObjectId) :=
  if b.get.isSome then b.next i + 1 else b.next i

def Machine.node (b : Machine) (i : ObjectId) : Object :=
  let method := (execKey,Descriptor.fresh (.object (b.exec i)))
  if b.set.isSome || b.get.isSome then
    proto 0 [(lastKey,.accessor (b.readId i) (b.writeId i) true true),method]
  else proto 0 [method]

theorem exec_present (b : Machine) (i : ObjectId) :
    (b.node i).own execKey = some (.fresh (.object (b.exec i))) := by
  rw [Machine.node]
  dsimp only
  split <;> rfl

theorem last_present {b : Machine} {i : ObjectId} (has : b.set.isSome || b.get.isSome) :
    (b.node i).own lastKey =
      some (.accessor (b.readId i) (b.writeId i) true true) := by
  rw [Machine.node]
  dsimp only
  rw [has];rfl

def method := proto RegExpIterator.functionPrototype

def optional (h : World) : Option α → Option ObjectId × World
  | none => (none,h)
  | some _ =>
    let (fn,t) := h.allocate method
    (some fn,t)

def make (b : Machine) (h : World) : Option (ObjectId × World) :=
  let (i,t) := h.allocate (proto 0)
  let (setter,u) := optional t b.set
  let (getter,v) := optional u b.get
  let (fn,w) := v.allocate method
  if setter = b.writeId i ∧ getter = b.readId i ∧ fn = b.exec i then
    some (i,w.setNode i (b.node i))
  else none

def Made (b : Machine) (h : World) (i : ObjectId) (w : World) :=
  ∃ t u v z, h.allocate (proto 0) = (i,t) ∧ h.node i = none ∧
    optional t b.set = (b.writeId i,u) ∧
    optional u b.get = (b.readId i,v) ∧
    v.allocate method = (b.exec i,z) ∧ w = z.setNode i (b.node i)

theorem made (hit : make b h = some (i,w)) : Made b h i w := by
  unfold make at hit
  dsimp only at hit
  split at hit
  next good =>
    obtain ⟨write,read,call⟩ := good
    cases hit
    let t := (h.allocate (proto 0)).2
    let u := (optional t b.set).2
    let v := (optional u b.get).2
    refine ⟨t,u,v,(v.allocate method).2,rfl,h.allocate_fresh (proto 0),?_,?_,?_,rfl⟩
    · rw [← write] <;> rfl
    · rw [← read] <;> rfl
    · rw [← call] <;> rfl
  next => cases hit

end JsProof.Test262.RegExpSplitDynamic
