import Test262ArrayFlatTypedImage
import ObjectDefineOwn
import ObjectLineage

/-!
Fixed length live Int32Array views have a backing store different from
their wrapper and a shared inherited length getter. The numeric keys
belong to the view, not the ordinary descriptor table.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatTyped
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

open ArrayFlatLike (enter entered Entered request engine mapped observe observed Observed)

open ForOf.Typed (cell)

def ctorId := source
def typedProto := control
def parentId := IteratorCells.Id.throwFn
def lengthFn := ArrayFlatLike.sizeGetter
def dataProto := key "prototype"

def target : Object := {prototype:=some typedProto}

def initial : Memory :=
  let top := plain.put lengthKey (.accessor (some lengthFn) none false true)
  let parent := ({prototype:=some parentId} : Object).put ArraySpecies.ctorKey
    (.data (.object ctorId) true false true)
  let ctor := ArrayAt.fn.put dataProto (.data (.object typedProto) false false false)
  ((ArrayFlatLike.initial.setNode parentId top).setNode typedProto parent).setNode ctorId ctor

theorem layout : Indexed.read initial ctorId dataProto = some (.object typedProto) ∧
    Indexed.read initial typedProto ArraySpecies.ctorKey = some (.object ctorId) ∧
    (initial.node parentId).map (fun o => o.own lengthKey) =
      some (some (.accessor (some lengthFn) none false true)) := ⟨rfl,rfl,rfl⟩

def Input.prepare (h : Memory) : Input → Option Memory
  | .length _ => some h
  | .list xs => (ArrayFlat.build h (xs.map num)).map Prod.snd

def allocate (h : Memory) (p : Input) : Option (Nat × Memory) := do
  let t ← p.prepare h
  guard (ready p)
  guard (checkedField t ctorId dataProto (.object typedProto))
  let (i,u) := t.allocate target
  let (_,k) := u.allocate plain
  return (i,k)

def Allocated (h : Memory) (p : Input) (i : Nat) (k : Memory) :=
  ∃ t u buf, p.prepare h = some t ∧ Reads t ctorId dataProto (.object typedProto) ∧
    t.allocate target = (i,u) ∧ u.allocate plain = (buf,k) ∧
    t.node i = none ∧ u.node i = some target ∧ u.node buf = none ∧ i ≠ buf ∧ Physical p i buf

theorem allocated {h p i k} (ok : allocate h p = some (i,k)) : Allocated h p i k := by
  obtain ⟨t,start,ok⟩ := unpack ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨_,check,ok⟩ := unpack ok
  cases ok
  have obj := t.node_allocate target
  have fresh := (t.allocate target).2.allocate_fresh plain
  refine ⟨t,_,_,start,checked_get (guarded check),rfl,rfl,t.allocate_fresh target,
    obj,fresh,?_,physical (guarded valid) _ _⟩
  intro eq
  change (t.allocate target).1 = ((t.allocate target).2.allocate plain).1 at eq
  rw [eq] at obj
  rw [fresh] at obj
  cases obj

def getter (id : Nat) : Properties.Fields := {getter:=some (some id)}

def poisonCtor (h : Memory) (receiver : Nat) : Option (Nat × Memory) := do
  let (f,t) := h.allocate ArrayAt.fn
  let o ← t.node receiver
  let next ← Properties.define o ArraySpecies.ctorKey (getter f)
  return (f,t.setNode receiver next)

def Poisoned (h : Memory) (receiver f : Nat) (u : Memory) :=
  ∃ t o next, h.allocate ArrayAt.fn = (f,t) ∧ t.node receiver = some o ∧
    Properties.Applied o ArraySpecies.ctorKey (getter f) next ∧ u = t.setNode receiver next

theorem poisoned {h i f u} (ok : poisonCtor h i = some (f,u)) : Poisoned h i f u := by
  obtain ⟨o,seen,ok⟩ := unpack ok
  obtain ⟨next,done,ok⟩ := unpack ok
  cases ok
  exact ⟨_,o,next,rfl,seen,Properties.define_iff.mp done,rfl⟩

theorem poison_installed (f : Nat) : Properties.define target ArraySpecies.ctorKey (getter f) =
    some (target.put ArraySpecies.ctorKey (.accessor (some f) none false false)) := rfl
end JsProof.Test262.ArrayFlatTyped
