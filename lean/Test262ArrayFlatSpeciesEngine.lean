import Test262ArrayFlatSpeciesRealm
import ObjectArrayFlatCreation

/-!
Single-realm selection via ArraySpeciesCreate. Only results carrying
array identity receive exotic array writes. A user constructor creates
an ordinary object with its own instance prototype.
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

structure Route where
  identity : Bool
  behavior : Yield
  custom : Option Custom

def direct (identity : Bool) := Route.mk identity (.regular (.datum .undef)) none

def Route.classify (p : Route) (_ : Memory) (i : Nat) : ArraySpecies.Kind :=
  if i = arrayCtor then .array 0
  else if i = ctor ∧ p.custom.isSome then .constructor else .other

def Route.construct (p : Route) (h : Memory) (i n : Nat) : Option (Outcome State ObjectId) := do
  if i = arrayCtor then return ← IteratorCells.arrayTarget h (some n)
  guard (decide (i = ctor))
  let spec ← p.custom
  spec.construct h i n

def Route.species (p : Route) : ArraySpecies.Ops State :=
  {ArrayFlat.species with
    get := p.behavior.access
    kind := p.classify
    construct := p.construct}

def Route.map (p : Route) (h : Memory) (args : ArrayCallback.Invocation) : Option Reply := do
  guard (decide (args.callback = .object mapper))
  let [x,_,.object _] := args.args | none
  return (.normal (if p.identity then x else .undef),h)

def define (h : Memory) (i k : Nat) (v : V) :=
  if h.extra.destinations.contains i then ArrayFrom.arrayDefine h i k v
  else ArrayFrom.ordinaryDefine h i k v

def Route.ops (p : Route) : Objects.ArrayFlat.Ops State :=
  let a := ArrayFlat.engine .empty
  {a with callback := {a.callback with
    allocate := ArraySpecies.create p.species
    create := define
    invoke := p.map}}

def request (i : ObjectId) : Objects.ArrayFlat.Request :=
  ⟨.flatMap (.object mapper) .undef,.object i⟩

def Route.run (p : Route) (h : Memory) (i : Nat) : Option Reply := do
  guard (checkedField h i (key "flatMap") (.object (ArrayFlat.fn true)))
  let z ← Objects.ArrayFlat.invoke p.ops 32 1 h (request i)
  guard (decide (z.2.extra.bad = false))
  return z

def Route.Ran (p : Route) (h : Memory) (i : Nat) (z : Reply) :=
  Reads h i (key "flatMap") (.object (ArrayFlat.fn true)) ∧
    Objects.ArrayFlat.Executes p.ops 32 1 h (request i) z ∧ z.2.extra.bad = false

theorem ran {p : Route} {h i z} (ok : p.run h i = some z) : p.Ran h i z := by
  obtain ⟨_,seen,ok⟩ := unpack ok
  obtain ⟨_,hit,ok⟩ := unpack ok
  obtain ⟨_,good,ok⟩ := unpack ok
  cases ok
  exact ⟨checked_get (guarded seen),Objects.ArrayFlat.invoke_iff.mp hit,
    of_decide_eq_true (guarded good)⟩

theorem creates {p : Route} {h i j t} (ok : p.Ran h i (.normal (.object j),t)) :
    ∃ len u v pos, Objects.ArrayFlat.measure p.ops h i = some (.normal len,u) ∧
      ArraySpecies.Creates p.species u i 0 (.normal j,v) ∧
      Objects.ArrayFlat.Into p.ops j 32 1 (some ⟨.object mapper,.undef⟩) (.finite 1)
        i v 0 len (.normal pos,t) ∧ pos ≤ ArraySearch.limit := by
  obtain ⟨len,u,v,pos,read,_,made,out,bound⟩ :=
    Objects.ArrayFlat.created_first (species := p.species) (fun _ _ _ => rfl) ok.2.1
  exact ⟨len,u,v,pos,read,made,out,bound⟩

theorem null_difference {p : Route} {h t j}
    (readable : ArraySpecies.skip p.species h j = false)
    (nullish : p.behavior.access h j ArraySpecies.speciesKey =
      some (.normal (.primitive .null),t)) :
    ArraySpecies.via p.species h 0 (.primitive .null) = some (.typeError,h) ∧
    ArraySpecies.via p.species h 0 (.object j) = IteratorCells.arrayTarget t (some 0) :=
  ⟨ArraySpecies.null_ctor ..,ArraySpecies.null_species readable nullish 0⟩

def custom (c : Custom) : Route := ⟨true,.constructor,some c⟩

theorem delegates {c : Custom} {h t j}
    (sameRealm : ArraySpecies.skip (custom c).species h j = false)
    (selected : Yield.constructor.access h j ArraySpecies.speciesKey =
      some (.normal (.object ctor),t)) :
    ArraySpecies.via (custom c).species h 0 (.object j) = c.construct t ctor 0 :=
  ArraySpecies.custom_species sameRealm selected (by rfl) 0
end JsProof.Test262.ArrayFlatSpecies
