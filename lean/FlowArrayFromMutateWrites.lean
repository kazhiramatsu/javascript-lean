import FlowArrayFromCellsMap
import FlowArrayFromCellsObserve
import Test262IteratorMutate

/-! Distinguish length updates from integer writes. Reject non-index
keys and unsuccessful deletion before committing the replacement. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMutateComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate store)
open Flow (Runs)
open Objects (ObjectId Key)
open Values (Datum Number)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells (Memory Elements)
open IteratorCells.Id (source control global mapFn)
open IteratorMutate
open GeneratorMeta (V key flag)
open Compound.ArithmeticNumber (sum product quotient)
variable {p : IteratorMutate.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum}

open Objects.Arrays (lengthOf asLength)
open Objects (Object)

def install (i : ObjectId) (result : Bool × Object) : Code Memory (Objects.Completion Unit) :=
  if result.1 then .read fun h => .write (h.setNode i result.2) (.done (.normal ()))
  else .blocked "failed array edit"

def editOne (i : ObjectId) (o : Object) (len : Nat) (k : Key) (x : V) :
    Code Memory (Objects.Completion Unit) :=
  if k = lengthKey then
    match x with
    | .primitive (.number n) => fetch (asLength n) fun size =>
      install i (Objects.Arrays.resize o len size)
    | _ => .blocked "invalid length"
  else fetch k.arrayIndex fun _ => install i (Objects.Arrays.writeElement o len true k x)

theorem edit_eq (i : ObjectId) (o : Object) (len : Nat) (k : Key) (x : V) (h : Memory) :
    effect (editOne i o len k x) h = (do
      let after ← arrayWrite o len k x
      return (.normal (),h.setNode i after)) := by
  unfold editOne arrayWrite
  by_cases length : k = lengthKey
  · rw [ite_eq_left length,ite_eq_left length]
    cases x with
    | primitive d =>
      cases d with
      | number n =>
        dsimp only
        rw [Flow.Linear.lookup]
        cases asLength n with
        | none => rfl
        | some size =>
          dsimp only [Bind.bind,Option.bind]
          cases Objects.Arrays.resize o len size with
          | mk ok after => cases ok <;> rfl
      | _ => rfl
    | _ => rfl
  · rw [ite_eq_right length,ite_eq_right length,Flow.Linear.lookup]
    cases k.arrayIndex with
    | none => rfl
    | some =>
      dsimp only [Bind.bind,Option.bind]
      cases Objects.Arrays.writeElement o len true k x with
      | mk ok after => cases ok <;> rfl

def put (i : ObjectId) (k : Key) (x : V) : Code Memory (Objects.Completion Unit) :=
  .read fun h => fetch (h.node i) fun o =>
    insist (decide (o.prototype = some IteratorCells.Id.arrayProto)) <|
      fetch (lengthOf o) fun
      | (len,true) => editOne i o len k x
      | _ => .blocked "non-writable length"

theorem put_eq (i : ObjectId) (k : Key) (x : V) (h : Memory) :
    effect (put i k x) h = IteratorMutate.put h i k x := by
  rw [put,effect,IteratorMutate.put]
  apply Flow.Linear.lookup_eq
  intro o
  rw [Flow.Linear.test]
  apply Flow.Linear.continue_eq
  intro
  apply Flow.Linear.lookup_eq
  rintro ⟨len,_|_⟩
  · rfl
  · exact edit_eq _ _ _ _ _ _

def remove (i : ObjectId) (k : Key) : Code Memory (Objects.Completion Unit) :=
  .read fun h => fetch (h.node i) fun o =>
    match o.own k with
    | none => .done (.normal ())
    | some d => insist d.configurable <|
      .write (h.setNode i (o.erase k)) (.done (.normal ()))

theorem remove_eq (i : ObjectId) (k : Key) (h : Memory) :
    effect (remove i k) h = IteratorMutate.remove h i k := by
  rw [remove,effect,IteratorMutate.remove,Objects.Deletion.remove]
  cases h.node i with
  | none => rfl
  | some o =>
    dsimp only [fetch,Bind.bind,Option.bind]
    cases o.own k with
    | none => rfl
    | some d => dsimp only; cases d.configurable <;> rfl

end JsProof.Test262.IteratorMutateComposition
