import Test262IteratorPassObject

/-! The for-of domain is a fresh dense array of primitives. Each
iteration calls a fresh factory closing over that iteration's binding.
The only observations are SameValue comparisons, so the wrapper
allocation cannot be observed by any other iteration. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorPass
open Objects
open Values (Datum)
open GeneratorMeta (V)
open IteratorTrace (Memory Cell root arrayProto)
open IteratorInputs (Atom demand State)
open Iteration.Indexed (plain collect start Collected)

def list (s : State) : List Atom → Option (List V × State)
  | [] => some ([],s)
  | a :: rest => do
    let (.normal v,t) ← demand s a | none
    let (vs,u) ← list t rest
    return (v :: vs,u)

def layout : Iteration.Indexed.Layout := ⟨root,arrayProto⟩
def empty : State := ⟨IteratorFrom.initial,none,[]⟩

def entries (items : List Atom) : Option (List V) := do
  let (values,t) ← list empty items
  let a ← Arrays.literal (some arrayProto) (values.map some)
  let (i,h) := t.heap.allocate a
  let (vs,_) ← collect (plain layout) (values.length+1) (start h i .value)
  return vs

def Enumerated (items : List Atom) (vs : List V) :=
  ∃ values t a i h endState, list empty items = some (values,t) ∧
    Arrays.literal (some arrayProto) (values.map some) = some a ∧
    t.heap.allocate a = (i,h) ∧ Collected (plain layout) (start h i .value) vs endState

theorem enumerated {items vs} (ok : entries items = some vs) : Enumerated items vs := by
  obtain ⟨⟨values,t⟩,args,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,array,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨xs,endState⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨values,t,a,_,_,endState,args,array,rfl,(Iteration.Indexed.collected ran).1⟩

def checkList (goal : Option Datum) : List V → Bool
  | [] => true
  | v :: vs => (passthrough v goal).isSome && checkList goal vs

inductive Checked (goal : Option Datum) : List V → Prop where
  | nil : Checked goal []
  | cons : Passed v goal → Checked goal vs → Checked goal (v :: vs)

theorem checked_list {goal vs} (ok : checkList goal vs = true) : Checked goal vs := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    obtain ⟨accepted,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases got : passthrough v goal with
    | none => rw [got] at accepted; cases accepted
    | some t => exact .cons (passed got) (ih rest)

inductive Program where
  | each (items : List Atom) (goal : Option Datum)
  | borrow (body : IteratorLive.Body) (groups : List Borrow)
  deriving Repr, Lean.ToExpr

def check : Program → Bool
  | .each items goal => (entries items).any (checkList goal)
  | .borrow b groups => borrows b groups

def Verified : Program → Prop
  | .each items goal => ∃ vs, Enumerated items vs ∧ Checked goal vs
  | .borrow b groups => BorrowedAll b groups

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | borrow => exact borrowed_all ok
  | each items goal =>
    cases got : entries items with
    | none => rw [check,got] at ok;cases ok
    | some vs =>
      rw [check,got] at ok
      exact ⟨vs,enumerated got,checked_list ok⟩

end JsProof.Test262.IteratorPass
