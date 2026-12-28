import Test262IteratorMutateMapper

/-!
Method evaluation keeps the iterator as the val getter's receiver.
Value is evaluated first, so this.isDone observes the getter's write
in the very same result object. The throwing variant never asks for
val. A shift uses the shared binary64 to Int32/Uint32 conversions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMutate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorCells (Elements PropertiesList Observation Memory State)
open IteratorCells.Read (binding value declaration Atoms pairs)
open IteratorBuild.Read (small equal expected)
open IteratorMap.Read (copy)
open IteratorCells (realm plain literal fields sized layout)
open Compound.ArithmeticNumber (sum product quotient)
open IteratorCells.Id (source control global mapFn)


def openFn : ObjectId := 20
def advanceFn : ObjectId := 21
def getterFn : ObjectId := 22
def index := key "index"
def finished := key "isDone"
def valKey := key "val"

def iterable := plain.put iteratorKey (.fresh (.object openFn))

def iterator :=
  let a := plain.put index (.fresh (ArrayFrom.index 0))
  let b := a.put nextKey (.fresh (.object advanceFn))
  let c := b.put finished (.fresh (flag false))
  c.put valKey (.accessor (some getterFn) none true true)

def loadCounter (xs : Elements) : Memory :=
  let h := realm iterable (literal xs) plain plain plain {}
  {h with nodes:=h.nodes ++ [plain,plain,plain]}

def getter (n base : Nat) (h : Memory) (i : ObjectId) : Option (V × Memory) := do
  let (j,t) ← increment h i index
  let u ← if j > n then setValue t i finished (flag true) else some t
  let .primitive (.number count) ← Indexed.read u i index | none
  let r ← Compound.ArithmeticNumber.run (.ofNat base) count .shl
  return (.primitive (.number r),u)

def readHook (n base : Nat) : Calls State := fun fn self args h =>
  if fn = getterFn ∧ args = [] then
    match self with
    | .object i =>
      match getter n base h i with
      | some (v,t) => (.normal v,t)
      | none => IteratorCells.bad h
    | _ => IteratorCells.bad h
  else IteratorCells.bad h

def nextCounter (n base : Nat) (h : Memory) (i : ObjectId) : Option (V × Memory) := do
  let call := readHook n base
  let (.normal x,t) ← get call h i valKey (.object i) h.nodes.length | none
  let (.normal (.primitive (.flag b)),u) ← get call t i finished (.object i) t.nodes.length | none
  let (id,z) := IteratorResult.create u IteratorCells.Id.root x b
  return (.object id,z)

def callCounter (n base : Nat) (failNext : Bool) : Calls State := fun fn self args h =>
  if fn = openFn ∧ self = .object source ∧ args = [] then
    let (i,t) := h.allocate iterator
    (.normal (.object i),t)
  else if fn = advanceFn ∧ args = [] then
    match self with
    | .object i =>
      if failNext then IteratorCells.thrown h
      else match nextCounter n base h i with
        | some (v,t) => (.normal v,t)
        | none => IteratorCells.bad h
    | _ => IteratorCells.bad h
  else readHook n base fn self args h

def counterOps (n base : Nat) (failNext : Bool) : ArrayFrom.Ops State :=
  let call := callCounter n base failNext
  {IteratorCells.ops call (!failNext) with
    hooks:={call,callable _ i := decide (i = openFn ∨ i = advanceFn ∨ i = getterFn)}}

theorem ordered {n base h i y t} (ok : nextCounter n base h i = some (y,t)) :
    ∃ x u b v j,
      Get (readHook n base) h i valKey (.object i) h.nodes.length (.normal x,u) ∧
      Get (readHook n base) u i finished (.object i) u.nodes.length (.normal (flag b),v) ∧
      IteratorResult.Created v IteratorCells.Id.root x b j t ∧ y = .object j := by
  obtain ⟨⟨status,u⟩,first,rest⟩ := unpack ok
  cases status with
  | normal x =>
    obtain ⟨⟨done,v⟩,second,rest⟩ := unpack rest
    cases done with
    | normal value =>
      cases value with
      | primitive d =>
        cases d <;> cases rest
        exact ⟨x,u,_,v,_,get_iff.mpr first,get_iff.mpr second,IteratorResult.created ..,rfl⟩
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest

theorem no_read (n base i h) :
    callCounter n base true advanceFn (.object i) [] h = IteratorCells.thrown h := rfl

theorem done_in_getter {n base i j h t x u}
    (ok : getter n base h i = some (x,u))
    (increased : increment h i index = some (j,t)) (ended : n < j) :
    Set IteratorCells.invoke t i finished (flag true) (.object i) t.nodes.length (.normal true,u) := by
  obtain ⟨⟨_,_⟩,did,ok⟩ := unpack ok
  cases Option.some.inj (increased.symm.trans did)
  dsimp only at ok
  rw [ite_eq_left ended] at ok
  obtain ⟨_,wrote,rest⟩ := unpack ok
  obtain ⟨v,_,rest⟩ := unpack rest
  cases v with
  | primitive d =>
    cases d with
    | number =>
      obtain ⟨_,_,done⟩ := unpack rest
      cases done
      exact assigned wrote
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorMutate
