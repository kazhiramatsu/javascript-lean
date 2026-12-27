import Test262AsyncGeneratorBrandBatch

/-!
Promise.all registers a single built-in resolve element per input. Its remaining count equals the number of inputs after the synchronous iteration. A rejection does not decrement that count. The first such rejection settles the aggregate, and later claims on the same capability are ignored by Async.State.settle. A normal value is stored at its original index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
open Async (Outcome)

def fail (i : Nat) : Outcome := .rejected (.testError i)

def inspect (i : Nat) (ctor : Target) : Outcome → Option Outcome
  | .fulfilled _ => some (fail i)
  | .rejected (.object id) => do
    guard (id = i)
    let ok ← ctor.matches
    return if ok then Async.unitResult else fail i
  | _ => none

theorem handler (i : Nat) (ctor : Target) :
    inspect i ctor (fault i) = some (if ctor.accepts then Async.unitResult else fail i) := by
  rw [fault,inspect,AsyncEdge.allowed rfl,instance_test]
  rfl

structure Actor where
  remaining : Nat
  values : List (Nat × Async.Value) := []
  reports : List Async.Value := []
  deriving Repr

def receive (n i : Nat) (s : Actor) : Outcome → Option (Actor × Ops)
  | .rejected e =>
    some (s,[.settle (group n) (.rejected e),.settle (hidden n i) Async.unitResult])
  | .fulfilled v => do
    let left+1 := s.remaining | none
    let data := {s with values := s.values ++ [(i,v)],remaining := left}
    let groupOps := if left = 0 then [AsyncEdge.Op.settle (group n) (array n)] else []
    return (data,groupOps ++ [.settle (hidden n i) Async.unitResult])

def answer : Outcome → Outcome
  | .fulfilled _ => Async.unitResult
  | .rejected e => .rejected e

def value : Outcome → Async.Value
  | .fulfilled v | .rejected v => v

def react (n : Nat) (s : Actor) : Job → Option (Actor × Ops)
  | (.inspect i ctor,r) => do return (s,[.settle (child i) (← inspect i ctor r)])
  | (.collect i,r) => receive n i s r
  | (.pass,r) => some (s,[.settle (passed n) (answer r)])
  | (.done,r) => some ({s with reports := s.reports ++ [value r]},
      [.settle (terminal n) Async.unitResult])

theorem rejected (n i : Nat) (s : Actor) (v : Async.Value) :
    react n s (.collect i,.rejected v) =
      some (s,[.settle (group n) (.rejected v),.settle (hidden n i) Async.unitResult]) := rfl

theorem last (n i : Nat) (s : Actor) (v : Async.Value) :
    react n {s with remaining := 1} (.collect i,.fulfilled v) =
      some ({s with remaining := 0,values := s.values ++ [(i,v)]},
        [.settle (group n) (array n),.settle (hidden n i) Async.unitResult]) := rfl

theorem earlier (n i k : Nat) (s : Actor) (v : Async.Value) :
    react n {s with remaining := k+2} (.collect i,.fulfilled v) =
      some ({s with remaining := k+1,values := s.values ++ [(i,v)]},
        [.settle (hidden n i) Async.unitResult]) := rfl

end JsProof.Test262.AsyncGeneratorBrand
