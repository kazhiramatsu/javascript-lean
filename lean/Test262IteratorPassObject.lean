import Test262IteratorPassBrand

/-! Observe the method actually read, independently of the binding
chosen by the script. Every borrowed call is on an isolated receiver,
with no intervening writes to the wrapper or to its source object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorPass
open Objects
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell root)
open IteratorFrom (property)
open IteratorPlan (iterCtor staticRead static_get)
open Iteration.Helper (Request)
open IteratorLive (Body State perform)

structure Borrow where
  method : Request
  receivers : List Receiver
  deriving Repr, Lean.ToExpr

def make (isClass : Bool) (b : Body) : Option State := do
  let s ← IteratorLive.setup ⟨isClass,b,none⟩
  IteratorLive.capture s (.object iterCtor)

def Made (isClass : Bool) (b : Body) (z : State) :=
  ∃ s, IteratorLive.setup ⟨isClass,b,none⟩ = some s ∧ IteratorLive.Captured s z

theorem made {cls b z} (ok : make cls b = some z) : Made cls b z := by
  obtain ⟨s,created,converted⟩ := Assign.bind_some_iff.mp ok
  exact ⟨s,created,IteratorLive.captured converted⟩

def borrow (b : Body) (q : Borrow) : Bool := Id.run do
  let some s := make true b | return false
  return decide (staticRead s.heap s.handle.id (property q.method) =
    some (.object (IteratorFrom.fn q.method))) && deny s q.method q.receivers

def Borrowed (b : Body) (q : Borrow) :=
  ∃ s, Made true b s ∧
    Get (IteratorLive.call s.receiver s.table) s.heap s.handle.id (property q.method)
      (.object s.handle.id) s.heap.nodes.length (.normal (.object (IteratorFrom.fn q.method)),s.heap) ∧
    AllDenied s q.method q.receivers

theorem borrowed {b q} (ok : borrow b q = true) : Borrowed b q := by
  cases got : make true b with
  | none => simp only [borrow,got] at ok; cases ok
  | some s =>
    simp only [borrow,got] at ok
    obtain ⟨loaded,denied⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨s,made got,static_get (of_decide_eq_true loaded) _,allDenied denied⟩

def borrows (b : Body) : List Borrow → Bool
  | [] => true
  | q :: qs => borrow b q && borrows b qs

inductive BorrowedAll (b : Body) : List Borrow → Prop where
  | nil : BorrowedAll b []
  | cons : Borrowed b q → BorrowedAll b qs → BorrowedAll b (q :: qs)

theorem borrowed_all {b qs} (ok : borrows b qs = true) : BorrowedAll b qs := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (borrowed first) (ih rest)

def captured (v : V) : Body := {answer := .captured v}

def expect (v : V) : Option Values.Datum → V
  | none => v
  | some d => .primitive d

def passthrough (v : V) (goal : Option Values.Datum) : Option Memory := do
  let s ← make false (captured v)
  let (.normal x,t) ← perform s .next [] | none
  guard (Properties.same x (expect v goal))
  return t

def Passed (v : V) (goal : Option Values.Datum) :=
  ∃ s t, Made false (captured v) s ∧ IteratorLive.Performed s .next (.normal (expect v goal),t)

theorem passed {v goal t} (ok : passthrough v goal = some t) : Passed v goal := by
  unfold passthrough at ok
  cases created : make false (captured v) with
  | none => rw [created] at ok;cases ok
  | some s =>
    rw [created] at ok
    obtain ⟨s',entry,tail⟩ := Assign.bind_some_iff.mp ok
    cases entry
    obtain ⟨⟨tag,h⟩,applied,rest⟩ := Assign.bind_some_iff.mp tail
    cases tag with
    | normal =>
      obtain ⟨_,hit,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      cases (Properties.same_iff _ _).mp (guarded hit)
      exact ⟨s,t,made created,IteratorLive.performed applied⟩
    | _ => cases rest

end JsProof.Test262.IteratorPass
