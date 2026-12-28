import Test262IteratorMutateWrites

/-!
The global var arrayIndex is an own writable global property.
The callbacks using this receive the Script's global object
explicitly. Plain callback this is never read. Failed assertions in
a callback mark the projection unsupported rather than pretending to
be the expected abrupt completion.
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


def counterKey := key "arrayIndex"

def globalObject (size : Option Nat) :=
  let o := plain.put counterKey (.data (.primitive (.number (.ofInt (-1)))) true true false)
  match size with
  | none => o
  | some n => o.put (key "originalLength") (.data (ArrayFrom.index n) true true false)

def Program.supplied : Program → Bool
  | .deleted .. | .identity .. => true
  | _ => false

def Program.self (p : Program) : V :=
  if p.supplied then .object global else .undef

def append (h : Memory) (i : Nat) : Option (V × Memory) := do
  let .primitive (.number length) ← Indexed.read h global (key "originalLength") | none
  let index ← sum length (.ofNat i)
  let k ← Arrays.asLength index
  let even ← product (.ofNat 2) (.ofNat i)
  let odd ← sum even (.ofNat 1)
  let t ← setValue h source (indexKey k) (.primitive (.number odd))
  return (← Indexed.read t source (indexKey i),t)

def update (h : Memory) (i : Nat) (v : Datum) : Option Memory := do
  let n ← Indexed.size h source
  if i+1 < n then
    let (.normal (),t) ← put h source (indexKey (i+1)) (.primitive v) | none
    return t
  return h

def mapped (p : Program) (h : Memory) (i : Nat) (v : V) : Option (V × Memory) := do
  match p with
  | .added .. =>
    guard (decide (Indexed.read h source (indexKey i) = some v))
    append h i
  | .deleted _ _ answer _ =>
    guard (decide (Indexed.read h source (indexKey i) = some v))
    return (.primitive answer,← splice h)
  | .updated _ write current _ =>
    let t ← update h i write
    guard (decide (v = .primitive current))
    return (v,t)
  | .identity .. =>
    guard (decide (Indexed.read h source (indexKey i) = some v))
    return (v,h)
  | .counter .. => none

def callback (p : Program) (h : Memory) (self : V) (args : List V) : Option (V × Memory) := do
  let [v,k] := args | none
  guard (decide (self = p.self))
  let (i,t) ← increment h global counterKey
  guard (decide (k = ArrayFrom.index i))
  mapped p t i v

def callMap (p : Program) : Calls State := fun fn self args h =>
  if fn = mapFn then
    match callback p h self args with
    | some (v,t) => (.normal v,t)
    | none => IteratorCells.bad h
  else IteratorCells.invoke fn self args h

theorem script_this (strict : Bool) (h : Memory) :
    ArrayCallback.bindThis IteratorCells.box global strict h (.object global) =
      some (.object global,h) := ArrayCallback.object_this

theorem bound {p h self v k y t}
    (ok : callback p h self [v,k] = some (y,t)) :
    self = p.self ∧ ∃ i u, increment h global counterKey = some (i,u) ∧
      k = ArrayFrom.index i ∧ mapped p u i v = some (y,t) := by
  obtain ⟨_,receiver,rest⟩ := unpack ok
  obtain ⟨⟨i,u⟩,next,rest⟩ := unpack rest
  obtain ⟨_,ordinal,done⟩ := unpack rest
  exact ⟨of_decide_eq_true (guarded receiver),i,u,next,
    of_decide_eq_true (guarded ordinal),done⟩

theorem shrink {xs ys a b h i v y t}
    (ok : mapped (.deleted xs ys a b) h i v = some (y,t)) :
    Indexed.read h source (indexKey i) = some v ∧ y = .primitive a ∧
    ∃ old start j work, Indexed.read h source lengthKey = some (.primitive (.number old)) ∧
      sum old (.ofInt (-1)) = some start ∧
      ArrayUpdate.Executes edit h (spliceAt start) (.normal (.object j),t) work := by
  obtain ⟨_,checked,rest⟩ := unpack ok
  obtain ⟨_,removed,done⟩ := unpack rest
  cases done
  exact ⟨of_decide_eq_true (guarded checked),rfl,spliced removed⟩
end JsProof.Test262.IteratorMutate
