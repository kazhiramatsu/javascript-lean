import Test262RegExpSubstitution

/-! The ordinary result object and its named groups object are built
in source order. A field may allocate a separate conversion object
or a getter, and duplicates are rejected before any replacement.
The string conversion registry and getter identities are disjoint
by fresh allocation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpResult
open Objects
open StringScripts (World proto)
open StringCast (Initializer Initialized initialized)

structure Frame where
  env : StringCast.Frame
  poisons : List ObjectId := []

def Frame.heap (x : Frame) := x.env.heap

def Frame.withHeap (x : Frame) (h : World) : Frame :=
  {x with env.heap := h}

inductive Cell where
  | data (v : Initializer)
  | poison
  deriving Lean.ToExpr

inductive Entry where
  | ordinary (c : Cell)
  | named (fields : List (Key × Cell))
  deriving Lean.ToExpr

abbrev Fields := List (Key × Entry)
abbrev Builder (A : Type) := Frame → A → Option (Descriptor × Frame)

def cell : Builder Cell := fun x c => do
  match c with
  | .data v =>
    let (value,t) ← StringCast.load x.env v
    return (.fresh value,{x with env := t})
  | .poison =>
    let (fn,t) := x.heap.allocate (proto RegExpIterator.functionPrototype)
    return (.accessor (some fn) none true true,⟨{x.env with heap := t},fn :: x.poisons⟩)

inductive Produced (x : Frame) : Cell → Descriptor → Frame → Prop where
  | data : Initialized x.env v value t →
      Produced x (.data v) (.fresh value) {x with env := t}
  | poison : x.heap.allocate (proto RegExpIterator.functionPrototype) = (fn,t) →
      x.heap.node fn = none → Produced x .poison (.accessor (some fn) none true true)
        ⟨{x.env with heap := t},fn :: x.poisons⟩

theorem produced (ok : cell x c = some (d,t)) : Produced x c d t := by
  cases c with
  | data v =>
    rw [cell] at ok
    obtain ⟨⟨value,y⟩,run,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .data (initialized run)
  | poison =>
    cases ok
    exact .poison rfl (x.heap.allocate_fresh (proto RegExpIterator.functionPrototype))

variable {A : Type} {build : Builder A} {i : ObjectId}

def fill (build : Builder A) (i : ObjectId) :
    List (Key × A) → Frame → Option Frame
  | [],x => some x
  | (k,item) :: rest,x => do
    let o ← x.heap.node i
    if o.own k = none then
      let (d,y) ← build x item
      fill build i rest (y.withHeap (y.heap.setNode i (o.put k d)))
    else none

inductive Filled (build : Builder A) (i : ObjectId) :
    List (Key × A) → Frame → Frame → Prop where
  | done : Filled build i [] x x
  | next : x.heap.node i = some o → o.own k = none → build x item = some (d,y) →
      Filled build i rest (y.withHeap (y.heap.setNode i (o.put k d))) t →
      Filled build i ((k,item) :: rest) x t

theorem filled (ok : fill build i fields x = some t) : Filled build i fields x t := by
  induction fields generalizing x with
  | nil => cases ok;exact .done
  | cons p rest ih =>
    obtain ⟨k,item⟩ := p
    rw [fill] at ok
    obtain ⟨o,node,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next fresh =>
      obtain ⟨⟨d,y⟩,made,done⟩ := Assign.bind_some_iff.mp tail
      exact .next node fresh made (ih done)
    next => cases tail

def literal (build : Builder A) (x : Frame) (entries : List (Key × A)) :
    Option (ObjectId × Frame) := do
  let (i,t) := x.heap.allocate (proto 0)
  return (i,← fill build i entries (x.withHeap t))

def Literal (build : Builder A) (x : Frame) (entries : List (Key × A)) (i : ObjectId)
    (t : Frame) :=
  ∃ u, x.heap.allocate (proto 0) = (i,u) ∧ x.heap.node i = none ∧
    u.node i = some (proto 0) ∧ Filled build i entries (x.withHeap u) t

theorem built (ok : literal build x entries = some (i,t)) : Literal build x entries i t := by
  rw [literal] at ok
  dsimp only at ok
  obtain ⟨y,made,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨_,rfl,x.heap.allocate_fresh (proto 0),x.heap.node_allocate (proto 0),filled made⟩

def entry : Builder Entry := fun x e => do
  match e with
  | .ordinary c => cell x c
  | .named fields =>
    let (i,y) ← literal cell x fields
    return (.fresh (.object i),y)

theorem nested (ok : entry x (.named fields) = some (d,t)) :
    ∃ i, d = .fresh (.object i) ∧ Literal cell x fields i t := by
  rw [entry] at ok
  obtain ⟨⟨i,y⟩,made,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨i,rfl,built made⟩

end JsProof.Test262.RegExpResult
