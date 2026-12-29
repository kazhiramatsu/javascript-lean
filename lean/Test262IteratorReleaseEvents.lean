import Test262IteratorReleaseCalls

/-! Preserve assertion order around a helper request. Binding its
result saves the returned identity. A later assertion reads the
fields on that object from the then-current heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRelease
open Objects Values
open GeneratorMeta (key guarded)
open Assignment.Closing (Hooks)
open IteratorTrace (Cell Memory)
open IteratorPlan (staticRead static_get)
open IteratorConsumer (resume Resumed)
open Iteration.Helper (Request)
open IteratorFrom (ObjectResult)

structure Reading where
  name : String
  datum : Datum
  deriving Repr, Lean.ToExpr

def inspect (h : Memory) (i : ObjectId) (r : Reading) :=
  decide (staticRead h i (key r.name) = some (.primitive r.datum))

def Inspected (h : Memory) (i : ObjectId) (r : Reading) :=
  ∀ op : Calls Cell, Get op h i (key r.name) (.object i) h.nodes.length
    (.normal (.primitive r.datum),h)

theorem inspected {h i r} (ok : inspect h i r = true) : Inspected h i r :=
  static_get (of_decide_eq_true ok)

inductive Event where
  | request (q : Request) (arg : Option Datum) (save : Bool)
  | error (custom : Bool)
  | result (fields : ObjectResult)
  | field (expected : Reading)
  deriving Repr, Lean.ToExpr

structure State where
  heap : Memory
  saved : Option ObjectId := none

def event (ops : Hooks Cell) (i j : ObjectId) (s : State) : Event → Option State
  | .request q arg save => do
    let (.normal (.object k),t) ← resume ops s.heap j q (arg.toList.map Objects.Value.primitive)
      | none
    return ⟨t,if save then some k else s.saved⟩
  | .error custom => do
    let out ← resume ops s.heap j .next []
    guard (IteratorLazy.checkError custom out)
    return {s with heap := out.2}
  | .result expected => do
    let some k := s.saved | none
    guard (IteratorLive.expect (.fields expected) (.normal (.object k),s.heap))
    return s
  | .field expected => do
    guard (inspect s.heap i expected)
    return s

inductive Executed (ops : Hooks Cell) (i j : ObjectId) (s : State) : Event → State → Prop where
  | request : Resumed ops s.heap j q (.normal (.object k),t) →
      Executed ops i j s (.request q arg save) ⟨t,if save then some k else s.saved⟩
  | error : Resumed ops s.heap j .next out → IteratorLazy.ErrorIs ops.call custom out →
      Executed ops i j s (.error custom) {s with heap := out.2}
  | result : s.saved = some k →
      IteratorLive.Expected (.fields v) (.normal (.object k),s.heap) →
      Executed ops i j s (.result v) s
  | field : Inspected s.heap i v → Executed ops i j s (.field v) s

theorem executed {ops i j s e u} (ok : event ops i j s e = some u) : Executed ops i j s e u := by
  cases e with
  | request q arg save =>
    obtain ⟨⟨tag,t⟩,ran,eq⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal value =>
      cases value with
      | object k => cases eq; exact .request (IteratorConsumer.resumed ran)
      | _ => cases eq
    | _ => cases eq
  | error custom =>
    obtain ⟨out,ran,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,seen,eq⟩ := Assign.bind_some_iff.mp tail
    cases eq
    exact .error (IteratorConsumer.resumed ran) (IteratorLazy.error_is (guarded seen) _)
  | result fields =>
    rw [event] at ok
    cases binding : s.saved with
    | none => rw [binding] at ok; cases ok
    | some k =>
      rw [binding] at ok
      obtain ⟨_,seen,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact .result binding (IteratorLive.expected (guarded seen))
  | field fields =>
    obtain ⟨_,seen,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact .field (inspected (guarded seen))

theorem argument_ignored (ops : Hooks Cell) (i j : ObjectId) (s : State)
    (q : Request) (arg : Option Datum) (save : Bool) :
    event ops i j s (.request q arg save) = event ops i j s (.request q none save) := rfl

def trace (ops : Hooks Cell) (i j : ObjectId) (s : State) : List Event → Option State
  | [] => some s
  | e::es => do trace ops i j (← event ops i j s e) es

inductive Trace (ops : Hooks Cell) (i j : ObjectId) : State → List Event → State → Prop where
  | nil : Trace ops i j s [] s
  | cons : Executed ops i j s e t → Trace ops i j t es u → Trace ops i j s (e::es) u

theorem traced {ops i j s es u} (ok : trace ops i j s es = some u) : Trace ops i j s es u := by
  induction es generalizing s with
  | nil => cases ok; exact .nil
  | cons e es ih =>
    obtain ⟨t,one,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (executed one) (ih tail)

end JsProof.Test262.IteratorRelease
