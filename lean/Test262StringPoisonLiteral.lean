import Test262StringPoisonRealm

/-! Ordinary object literals expose own enumerable configurable keys.
Data properties are writable. A getter has no setter, so later strict
assignment through it is outside the successful branch. Initializers
are evaluated in source order, retaining every allocated identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringPoison
open Objects
open Values (Text Datum)
open StringScripts (World proto)

inductive Member where
  | datum (d : Datum)
  | symbol
  | empty
  | get (g : StringFlags.Getter)
  | error
  | blocked (monitored : Bool) (text : Text)
  deriving Repr, Lean.ToExpr

abbrev Entries := List (Key × Member)

def field (s : Frame) : Member → Descriptor × Frame
  | .datum d => (.fresh (.primitive d),s)
  | .symbol =>
    let h := s.heap
    (.fresh (.symbol (13+h.extra.issued)),s.put {h with extra.issued := h.extra.issued+1})
  | .empty =>
    let (i,h) := s.heap.allocate (proto 0)
    (.fresh (.object i),s.put h)
  | .get g =>
    let (i,h) := s.heap.allocate {}
    let callbacks := (i,g) :: s.realm.scope.callbacks
    (.accessor (some i) none true true,{s with realm.heap := h,realm.scope.callbacks := callbacks})
  | .error => (.fresh (.object s.heap.nodes.length),s.put (StringFlags.throwing s.heap))
  | .blocked tick text =>
    let (i,h) := s.heap.allocate {}
    (.fresh (.object i),{s with realm.heap := h,handlers := (i,⟨tick,text⟩) :: s.handlers})

def fields (i : ObjectId) : Entries → Frame → Option Frame
  | [],s => some s
  | (k,v) :: tail,s => do
    let o ← s.heap.node i
    if o.own k = none then
      let (d,t) := field s v
      fields i tail (t.put (t.heap.setNode i (o.put k d)))
    else none

inductive Built (i : ObjectId) : Entries → Frame → Frame → Prop where
  | nil : Built i [] s s
  | cons : s.heap.node i = some o → o.own k = none → field s v = (d,t) →
      Built i tail (t.put (t.heap.setNode i (o.put k d))) u →
      Built i ((k,v) :: tail) s u

theorem built (ok : fields i entries s = some u) : Built i entries s u := by
  induction entries generalizing s with
  | nil => cases ok; exact .nil
  | cons p _ ih =>
    obtain ⟨k,v⟩ := p
    obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next vacant => exact .cons hit vacant rfl (ih rest)
    next => cases rest

inductive Literal where
  | regexp (rx : StringFlags.Literal)
  | ordinary (entries : Entries)
  deriving Repr, Lean.ToExpr

def reserve (s : Frame) := s.heap.allocate (proto 0)

def load (s : Frame) : Literal → Option (ObjectId × Frame)
  | .regexp rx =>
    if rx.valid then some ((StringFlags.create s.realm rx.codes).1,
      {s with realm := (StringFlags.create s.realm rx.codes).2}) else none
  | .ordinary entries => do
    let (i,h) := reserve s
    return (i,← fields i entries (s.put h))

inductive Loaded (s : Frame) : Literal → ObjectId → Frame → Prop where
  | regexp : rx.valid = true → StringFlags.Allocated s.realm rx i r →
      Loaded s (.regexp rx) i {s with realm := r}
  | ordinary : reserve s = (i,h) → s.heap.node i = none → h.node i = some (proto 0) →
      Built i entries (s.put h) t → Loaded s (.ordinary entries) i t

theorem loaded (ok : load s x = some (i,t)) : Loaded s x i t := by
  cases x with
  | regexp rx =>
    rw [load] at ok
    split at ok
    next valid => cases ok; exact .regexp valid (StringFlags.allocated s.realm rx)
    next => cases ok
  | ordinary =>
    obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .ordinary rfl (s.heap.allocate_fresh (proto 0)) (s.heap.node_allocate (proto 0)) (built hit)

def overwrite (s : Frame) (i : ObjectId) (entries : Entries) : Option Frame := do
  let (j,t) ← load s (.ordinary entries)
  let (.normal true,h) ← Objects.set (StringFlags.getter t.realm.scope)
    t.heap i Strings.Protocol.flags (.object j) (.object i) 3 | none
  return t.put h

def Overwritten (s : Frame) (i : ObjectId) (entries : Entries) (u : Frame) :=
  ∃ j t h, Loaded s (.ordinary entries) j t ∧
    Objects.Set (StringFlags.getter t.realm.scope) t.heap i Strings.Protocol.flags
      (.object j) (.object i) 3 (.normal true,h) ∧ u = t.put h

theorem overwritten (ok : overwrite s i entries = some u) : Overwritten s i entries u := by
  obtain ⟨⟨j,t⟩,alloc,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,put,finish⟩ := Assign.bind_some_iff.mp rest
  split at finish
  next => cases finish; exact ⟨j,t,_,loaded alloc,set_iff.mpr put,rfl⟩
  next => cases finish

end JsProof.Test262.StringPoison
