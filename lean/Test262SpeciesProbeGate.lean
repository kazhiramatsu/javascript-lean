import Test262SpeciesProbeNative
import Test262DescriptorRules

/-! The source array and its constructor holder are inspected only through
data properties. The guard below is a side-effect-free certificate of the
premises for Get and ArraySpeciesCreate. In particular the length premise
does not insert an early Get into the execution of concat. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesProbes
open Objects
open DescriptorScripts (guard_then)

def branded (h : Realm) (source : ObjectId) : Bool :=
  match SpeciesScripts.resolve h source with
  | some (some i) => (h.node i).isSome && h.extra.arrays.contains i
  | _ => false

def dataRead (h : Realm) (id : ObjectId) (k : Key) : Option V := do
  let some base ← SpeciesScripts.resolve h id | none
  let some hit ← search h base k h.nodes.length | none
  let .data value .. := hit.descriptor | none
  return value

def objectRead (h : Realm) (id : ObjectId) (k : Key) : Option ObjectId := do
  let .object ref ← dataRead h id k | none
  return ref

def lengthRead (h : Realm) (id : ObjectId) : Option Values.Number := do
  let .primitive (.number n) ← dataRead h id Assign.lengthKey | none
  return n

def gate (h : Realm) (source candidate : ObjectId) : Option Values.Number := do
  guard (branded h source)
  let n ← lengthRead h source
  let ctor ← objectRead h source ArraySpecies.ctorKey
  guard (!ArraySpecies.skip SpeciesScripts.species h ctor)
  let id ← objectRead h ctor ArraySpecies.speciesKey
  guard (id == candidate && SpeciesScripts.callable h (.object id) &&
    !(SpeciesScripts.kind h id).constructible)
  return n

variable {h : Realm} {id : ObjectId} {k : Key} {v : V} {source candidate : ObjectId}
  {x : Values.Number}

theorem brand_get (ok : branded h source = true) :
    SpeciesScripts.isArray h source = some (.normal true,h) := by
  rw [branded] at ok
  rw [SpeciesScripts.isArray]
  cases live : SpeciesScripts.resolve h source with
  | none => rw [live] at ok; cases ok
  | some slot =>
    cases slot with
    | none => rw [live] at ok; cases ok
    | some base =>
      rw [live] at ok
      obtain ⟨present,array⟩ := Bool.and_eq_true _ _ |>.mp ok
      dsimp only [Bind.bind,Option.bind]
      rw [present,array]
      rfl

theorem data_get (ok : dataRead h id k = some v) :
    SpeciesScripts.get h id k = some (.normal v,h) := by
  obtain ⟨base,alive,rest⟩ := Assign.bind_some_iff.mp ok
  obtain _ | base := base
  · cases rest
  obtain ⟨hit,found,eq⟩ := Assign.bind_some_iff.mp rest
  obtain _ | ⟨owner,d⟩ := hit
  · cases eq
  cases d with
  | accessor => cases eq
  | data =>
    cases eq
    rw [SpeciesScripts.get,alive]
    dsimp only [Bind.bind,Option.bind]
    rw [found]
    rfl

theorem object_get {ref : ObjectId} (ok : objectRead h id k = some ref) :
    SpeciesScripts.get h id k = some (.normal (.object ref),h) := by
  obtain ⟨value,seen,rest⟩ := Assign.bind_some_iff.mp ok
  cases value with
  | object => cases rest; exact data_get seen
  | _ => cases rest

theorem length_get (ok : lengthRead h id = some x) :
    SpeciesScripts.get h id Assign.lengthKey = some (.normal (.primitive (.number x)),h) := by
  obtain ⟨value,seen,rest⟩ := Assign.bind_some_iff.mp ok
  cases value with
  | primitive d =>
    cases d with
    | number => cases rest; exact data_get seen
    | _ => cases rest
  | _ => cases rest

structure Invalid (h : Realm) (source candidate : ObjectId) (x : Values.Number) : Prop where
  array : SpeciesScripts.isArray h source = some (.normal true,h)
  size : SpeciesScripts.get h source Assign.lengthKey = some (.normal (.primitive (.number x)),h)
  selected : ∃ ctor,
    SpeciesScripts.get h source ArraySpecies.ctorKey = some (.normal (.object ctor),h) ∧
    ArraySpecies.skip SpeciesScripts.species h ctor = false ∧
    SpeciesScripts.get h ctor ArraySpecies.speciesKey = some (.normal (.object candidate),h)
  callable : SpeciesScripts.callable h (.object candidate) = true
  absent : (SpeciesScripts.kind h candidate).constructible = false

theorem invalid (ok : gate h source candidate = some x) : Invalid h source candidate x := by
  obtain ⟨brand,rest⟩ := guard_then.mp ok
  obtain ⟨n,len,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨ctor,ctorRead,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨hasCtor,rest⟩ := guard_then.mp rest
  obtain ⟨i,fnRead,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨valid,eq⟩ := guard_then.mp rest
  obtain ⟨both,absent⟩ := (Bool.and_eq_true _ _).mp valid
  obtain ⟨same,canCall⟩ := (Bool.and_eq_true _ _).mp both
  rw [Bool.not_eq_true'] at absent hasCtor
  have sameId : i = candidate := Nat.eq_of_beq_eq_true same
  cases sameId
  cases eq
  exact ⟨brand_get brand,length_get len,⟨_,object_get ctorRead,hasCtor,object_get fnRead⟩,canCall,absent⟩

theorem Invalid.reject (no : Invalid h source candidate x) (size : Nat) :
    ArraySpecies.Creates SpeciesScripts.species h source size (.typeError,h) := by
  obtain ⟨ctor,found,readable,selected⟩ := no.selected
  apply ArraySpecies.create_iff.mp
  rw [ArraySpecies.selected (ops := SpeciesScripts.species) no.array found]
  exact ArraySpecies.invalid_species readable selected no.absent size

end JsProof.Test262.SpeciesProbes
