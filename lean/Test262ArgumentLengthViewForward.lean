import Test262ArgumentLengthViewApply

/-! A separate arguments object is allocated at entry to the callback. Its entire mapped index list is empty, even in sloppy mode. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def inner (strict : Bool) (xs : List V) : Object :=
  withMethods strict (Arguments.visible 0 xs) (if strict then 1 else 5) 2

def enter (strict : Bool) : FunctionDispatch.Invoke Unit := fun h i _ vs =>
  if i = 5 then some (.normal .undef,(h.allocate (inner strict vs)).2) else none

def outer (strict : Bool) (x : V) (n : Nat) := heap (changed strict [x] (n+1))

def entered (strict : Bool) (x : V) (n : Nat) :=
  ((outer strict x n).allocate (inner strict (values [x] 0 (n+1)))).2

theorem delivered (strict x n) (room : n+1 ≤ Arrays.maxLength) :
    FunctionDispatch.run callable (provide ops (n+1)) (enter strict) (outer strict x n)
      (.primitive .null) arguments (.object 5) = some (.normal .undef,entered strict x n) :=
  forward (strict:=strict) (xs:=[x]) (enter strict) (show 1 ≤ Arrays.maxLength from by decide) room (Nat.le_refl _) rfl

theorem allocated (strict x n) :
    (entered strict x n).node 6 = some (inner strict (values [x] 0 (n+1))) :=
  Heap.node_allocate _ _

theorem reads_length (strict x n) :
    Get inert (entered strict x n) 6 lengthKey (.object 6) 1
      (.normal (num (n+1)),entered strict x n) := by
  refine ⟨_,.own (allocated ..) ?_,.data (w:=true) (e:=false) (c:=true)⟩
  rw [inner,withMethods,Object.own_put_other _ (show lengthKey ≠ .symbol 0 from by decide),
    Object.own_put_other _ (show lengthKey ≠ calleeKey from by decide),
    Arguments.initial_length,size]
  rfl

theorem reads_cell (strict x n k v) (room : n+1 ≤ Arrays.maxLength) (valid : k < n+1)
    (item : Arguments.atIndex (values [x] 0 (n+1)) k = some v) :
    Get inert (entered strict x n) 6 (indexKey k) (.object 6) 1
      (.normal v,entered strict x n) := by
  have idx := Nat.lt_of_lt_of_le valid room
  have disjoint : indexKey k ≠ calleeKey := by
    intro eq
    have ok := Arrays.indexKey_parses idx
    rw [eq] at ok
    cases ok
  refine ⟨_,.own (allocated ..) ?_,.data (w:=true) (e:=true) (c:=true)⟩
  rw [inner,withMethods,Object.own_put_other _ (show indexKey k ≠ .symbol 0 from by intro eq; cases eq),
    Object.own_put_other _ disjoint,
    Arguments.initial_index _ _ _ (by rw [size]; exact room) idx,item]
  rfl

end JsProof.Test262.ArgumentLengthView
