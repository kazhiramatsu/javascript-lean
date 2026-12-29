import Test262ArraySpliceWritesSyntax
import ObjectArrayForward

/-!
The source and log are dense literals. Both prototype writes start
from the standard writable properties. A separately allocated array
is created inside the chosen constructor. The nested proxies have
fixed fresh identities and are enabled only after array allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySpliceWrites
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto arrayCtor root)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get)
open Assign (lengthKey indexKey)
open Assignments (ascii)

def localCtor := IteratorCells.Id.control
def journal := IteratorCells.Id.expected
def blank := IteratorCells.Id.repeated
def custom := 20
def callback := 21
def handler := 22
def inner := 23
def outer := 24
def spliceId := 25
def pushId := 26

def method (o : Object) (s : String) (f : Nat) :=
  o.put (key s) (.data (.object f) true false true)

def parent := method (method IteratorCells.arrayPrototype "splice" spliceId) "push" pushId
def hooks := plain.put (key "get") (.fresh (.object callback))

def initial (xs : List Datum) : Memory :=
  let h := IteratorCells.realm (literal (xs.map some)) plain (literal []) plain plain {}
  let t := (h.setNode root (method {} "hasOwnProperty" ArrayHolder.ownId)).setNode arrayProto parent
  {t with nodes := t.nodes ++ [plain,plain,hooks,plain,plain,plain,plain,plain,plain,plain,plain,plain]}

theorem initialized (xs : List Datum) :
    (initial xs).node source = some (literal (xs.map some)) ∧
    (initial xs).node journal = some (literal []) ∧
    (initial xs).node handler = some hooks ∧
    (initial xs).node blank = some plain ∧ (initial xs).nodes.length = 32 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def branded (h : Memory) (i : Nat) :=
  i == source || i == journal || i == arrayProto || h.extra.destinations.contains i

def make (h : Memory) (ctor n : Nat) : Option (Outcome State ObjectId) := do
  guard (decide (ctor = custom ∨ ctor = arrayCtor))
  let o ← Arrays.construct (some arrayProto) [num n]
  let (i,t) := h.allocate o
  let u := {t with extra := {t.extra with destinations := i :: t.extra.destinations}}
  return (.normal (if ctor = custom then outer else i),u)

def creation : ArraySpecies.Ops State :=
  {IteratorMutate.species with
    kind := fun _ i => if i = custom then .constructor else if i = arrayCtor then .array 0 else .other
    construct := make}

theorem constructed {h t : Memory} {ctor n i : Nat}
    (ok : make h ctor n = some (.normal i,t)) :
    (ctor = custom ∨ ctor = arrayCtor) ∧
    ∃ o j u, Arrays.Constructs (some arrayProto) [num n] (some o) ∧
      h.allocate o = (j,u) ∧ t = {u with extra := {u.extra with destinations := j :: u.extra.destinations}} ∧
      i = (if ctor = custom then outer else j) := by
  obtain ⟨_,guardedCtor,rest⟩ := unpack ok
  obtain ⟨o,done,eq⟩ := unpack rest
  cases eq
  exact ⟨of_decide_eq_true (guarded guardedCtor),_,_,_,Arrays.construct_iff.mp done,rfl,rfl,rfl⟩

def Ordinary.before (p : Ordinary) := initial [.text p.first,.text p.second,.text p.third]
def Ordinary.start (p : Ordinary) : Option Memory := do
  let (.normal (),t) ← Arrays.Forward.set branded Proxies.inert p.before arrayProto
    (indexKey 0) (.primitive (.text p.inherited)) | none
  return t

def Trapped.before (p : Trapped) := initial [.number (.ofNat p.first),.number (.ofNat p.second)]
def Trapped.start (p : Trapped) : Option Memory := do
  let h ← IteratorMutate.setValue p.before source ArraySpecies.ctorKey (.object localCtor)
  guard (checkedField h source ArraySpecies.ctorKey (.object localCtor))
  IteratorMutate.setValue h localCtor IteratorCells.speciesKey (.object custom)

theorem Trapped.started {p : Trapped} {t : Memory} (ok : p.start = some t) :
    ∃ h, Set IteratorCells.invoke p.before source ArraySpecies.ctorKey (.object localCtor)
      (.object source) p.before.nodes.length (.normal true,h) ∧
      Get IteratorCells.invoke h source ArraySpecies.ctorKey (.object source)
        h.nodes.length (.normal (.object localCtor),h) ∧
      Set IteratorCells.invoke h localCtor IteratorCells.speciesKey (.object custom)
        (.object localCtor) h.nodes.length (.normal true,t) := by
  obtain ⟨h,first,rest⟩ := unpack ok
  obtain ⟨_,visible,second⟩ := unpack rest
  exact ⟨_,IteratorMutate.assigned first,checked_get (guarded visible),IteratorMutate.assigned second⟩
end JsProof.Test262.ArraySpliceWrites
