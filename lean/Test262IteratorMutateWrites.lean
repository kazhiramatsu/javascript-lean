import Test262IteratorMutateRead

/-!
Use Set for ordinary numeric keys and the actual array write and
resize rules for fresh arrays with writable length. Splice allocates
through ArraySpeciesCreate before copying the removed item. All
successful edits have a complete ordered property-operation trace.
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


def setValue (h : Memory) (i : ObjectId) (k : Key) (v : V) : Option Memory := do
  let (.normal _,t) ← strictSet IteratorCells.invoke h i k v (.object i) h.nodes.length | none
  return t

def increment (h : Memory) (i : ObjectId) (k : Key) : Option (Nat × Memory) := do
  let .primitive (.number old) ← Indexed.read h i k | none
  let new ← sum old (.ofNat 1)
  let t ← setValue h i k (.primitive (.number new))
  return (← Arrays.asLength new,t)

def arrayWrite (o : Object) (len : Nat) (k : Key) (v : V) : Option Object := do
  if k = lengthKey then
    let .primitive (.number x) := v | none
    let (true,r) := Arrays.resize o len (← Arrays.asLength x) | none
    return r
  else
    let _ ← k.arrayIndex
    let (true,r) := Arrays.writeElement o len true k v | none
    return r

def put (h : Memory) (i : ObjectId) (k : Key) (v : V) : Option (Outcome State Unit) := do
  let o ← h.node i
  guard (decide (o.prototype = some IteratorCells.Id.arrayProto))
  let (n,true) ← Arrays.lengthOf o | none
  return (.normal (),h.setNode i (← arrayWrite o n k v))

def remove (h : Memory) (i : ObjectId) (k : Key) : Option (Outcome State Unit) := do
  let (.normal true,t) ← Deletion.remove h i k | none
  return (.normal (),t)

def species : ArraySpecies.Ops State :=
  {IteratorCells.species with
    isArray := fun h i => if i = source then some (.normal true,h) else none}

def edit : ArrayEdit.Ops State where
  base := (IteratorCells.callback .undef).base
  allocate := ArraySpecies.create species
  create := ArrayFrom.arrayDefine
  put := put
  erase := remove

def spliceAt (start : Number) : ArrayUpdate.Request :=
  ⟨.cut .splice,.object source,[.primitive (.number start),ArrayFrom.index 1]⟩

def splice (h : Memory) : Option Memory := do
  let .primitive (.number n) ← Indexed.read h source lengthKey | none
  let start ← sum n (.ofInt (-1))
  let (.normal (.object _),t) ← ArrayUpdate.invoke edit h (spliceAt start) 12 | none
  return t

variable {h t : Memory} {i : ObjectId} {k : Key} {x : V} {n : Nat}

theorem assigned (ok : setValue h i k x = some t) :
    Set IteratorCells.invoke h i k x (.object i) h.nodes.length (.normal true,t) := by
  obtain ⟨⟨status,_⟩,set,rest⟩ := unpack ok
  obtain ⟨⟨r,_⟩,made,eq⟩ := Assign.map_some set
  cases r with
  | normal yes =>
    cases yes <;> cases eq <;> cases rest
    exact set_iff.mpr made
  | _ => cases eq;cases rest

theorem increased (ok : increment h i k = some (n,t)) :
    ∃ old new, Indexed.read h i k = some (.primitive (.number old)) ∧
      sum old (.ofNat 1) = some new ∧ Arrays.asLength new = some n ∧
      Set IteratorCells.invoke h i k (.primitive (.number new)) (.object i)
        h.nodes.length (.normal true,t) := by
  obtain ⟨v,read,rest⟩ := unpack ok
  cases v with
  | primitive d =>
    cases d with
    | number old =>
      obtain ⟨_,added,rest⟩ := unpack rest
      obtain ⟨_,stored,rest⟩ := unpack rest
      obtain ⟨_,len,done⟩ := unpack rest
      cases done
      exact ⟨old,_,read,added,len,assigned stored⟩
    | _ => cases rest
  | _ => cases rest

theorem erased (ok : remove h i k = some (.normal (),t)) :
    Deletion.Removed h i k (.normal true,t) := by
  obtain ⟨⟨status,_⟩,removed,rest⟩ := unpack ok
  cases status with
  | normal yes => cases yes <;> cases rest;exact Deletion.remove_iff.mp removed
  | _ => cases rest

theorem spliced (ok : splice h = some t) :
    ∃ old start j work, Indexed.read h source lengthKey = some (.primitive (.number old)) ∧
      sum old (.ofInt (-1)) = some start ∧
      ArrayUpdate.Executes edit h (spliceAt start) (.normal (.object j),t) work := by
  obtain ⟨v,read,rest⟩ := unpack ok
  cases v with
  | primitive d =>
    cases d with
    | number old =>
      obtain ⟨_,added,rest⟩ := unpack rest
      obtain ⟨⟨status,_⟩,ran,rest⟩ := unpack rest
      cases status with
      | normal val =>
        cases val <;> cases rest
        obtain ⟨_,exec,_⟩ := ArrayUpdate.invoke_iff.mp ran
        exact ⟨old,_,_,_,read,added,exec⟩
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorMutate
