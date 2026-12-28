import Test262ArrayFlatSpeciesRead

/-!
One ordinary realm. The accessor receives its owner and no arguments.
Getter and constructor counters are actual data properties. Abrupt
completion preserves both updates and the newly allocated receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatSpecies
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
open ArrayFlat (Term Reply Reads)
open ArrayFlat.Read (atom)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment increased)

def ctor := source
def prototype := control
def mapper := expected
def getter := repeated
def protoKey := key "prototype"
def address := IteratorCells.speciesKey
def readDesc := Descriptor.accessor (some getter) none true true
def holder := plain.put address readDesc

def initial : Memory :=
  let p := plain.put ArraySpecies.ctorKey (.data (.object ctor) true false true)
  let f := ArrayAt.fn.put protoKey (.data (.object prototype) true false false)
  let h := (ArrayFlat.initial.setNode ctor f).setNode prototype p
  (h.setNode mapper ArrayAt.fn).setNode getter ArrayAt.fn

theorem method : ArrayFlat.HasMethod initial true (ascii "function") :=
  ArrayFlat.available rfl

theorem layout : Indexed.read initial ctor protoKey = some (.object prototype) ∧
    Indexed.read initial prototype ArraySpecies.ctorKey = some (.object ctor) ∧
    holder.own address = some readDesc := ⟨rfl,rfl,Object.own_put ..⟩

def Yield.run (h : Memory) : Yield → Option Reply
  | .regular x => do
    let (v,t) ← x.one false h
    return (.normal v,t)
  | .abrupt => some (ArrayCopy.raise ArrayCopy.testProto h)
  | .constructor => some (.normal (.object ctor),h)

def Yield.invoke (y : Yield) (h : Memory) (self : V) (args : List V) : Option Reply := do
  let .object i := self | none
  guard (decide (args = [] ∧ h.node i = some holder))
  let (_,u) ← increment h global (key "called")
  y.run u

def Yield.calls (y : Yield) : Calls State := fun f self args h =>
  if f = getter then (y.invoke h self args).getD (ArrayCopy.unknown h)
  else IteratorCells.invoke f self args h

def Yield.access (y : Yield) (h : Memory) (i : Nat) (k : Key) :=
  let property := if k = ArraySpecies.speciesKey then address else k
  Objects.get y.calls h i property (.object i) h.nodes.length

theorem access {y : Yield} {h i k result} (hit : y.access h i k = some result) :
    Get y.calls h i (if k = ArraySpecies.speciesKey then address else k)
      (.object i) h.nodes.length result := get_iff.mpr hit

theorem invoked {y : Yield} {h self args result}
    (hit : y.invoke h self args = some result) :
    ∃ i n u, self = .object i ∧ h.node i = some holder ∧ args = [] ∧
      increment h global (key "called") = some (n,u) ∧ y.run u = some result := by
  cases self with
  | object id =>
    obtain ⟨_,check,ok⟩ := unpack hit
    obtain ⟨⟨n,u⟩,inc,done⟩ := unpack ok
    obtain ⟨arguments,node⟩ := of_decide_eq_true (guarded check)
    exact ⟨id,n,u,rfl,node,arguments,inc,done⟩
  | _ => cases hit

def Custom.endResult (p : Custom) (j : Nat) (h : Memory) : Outcome State ObjectId :=
  if p.throws then
    let (e,u) := exception ArrayCopy.testProto h
    (.throwValue e,u)
  else (.normal j,h)

def Custom.construct (p : Custom) (h : Memory) (newTarget n : Nat) :
    Option (Outcome State ObjectId) := do
  let .object proto ← Indexed.read h newTarget protoKey | none
  let (j,t) := h.allocate {prototype:=some proto}
  guard (decide (newTarget = ctor ∧ n = p.size))
  let (_,u) ← increment t global (key "ctorCalled")
  return p.endResult j u

theorem constructed {p : Custom} {h newTarget n result}
    (ok : p.construct h newTarget n = some result) :
    newTarget = ctor ∧ n = p.size ∧ ∃ proto j t count u,
      Reads h newTarget protoKey (.object proto) ∧
      h.allocate {prototype:=some proto} = (j,t) ∧ h.node j = none ∧
      increment t global (key "ctorCalled") = some (count,u) ∧ result = p.endResult j u := by
  obtain ⟨v,read,ok⟩ := unpack ok
  cases v with
  | object i =>
    obtain ⟨_,seen,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,inc,done⟩ := unpack ok
    cases done
    obtain ⟨sameCtor,sameN⟩ := of_decide_eq_true (guarded seen)
    exact ⟨sameCtor,sameN,i,_,_,_,_,Indexed.get_data read _,rfl,
      h.allocate_fresh {prototype:=some i},inc,rfl⟩
  | _ => cases ok

def counters (p : Custom) (h : Memory) := checkedField h global (key "called") (num p.getterCount) &&
  checkedField h global (key "ctorCalled") (num p.constructorCount)

theorem tracked {p h} (ok : counters p h = true) :
    Reads h global (key "called") (num p.getterCount) ∧
    Reads h global (key "ctorCalled") (num p.constructorCount) :=
  ⟨checked_get (Bool.and_eq_true_iff.mp ok).1,checked_get (Bool.and_eq_true_iff.mp ok).2⟩
end JsProof.Test262.ArrayFlatSpecies
