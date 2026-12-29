import Test262ArraySortDeletePlan
import ObjectArrayDescriptor
import Test262ArrayFlatObserve

/-!
The third slot is absent during collection. Every comparison defines
it through a full data descriptor. The first define locks it, and all
later calls repeat the same legal redefinition. The descriptor literal
uses a private scratch identity, not visible beyond ToPropertyDescriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned)
open ArrayThis (checkedField checked_get methodId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed)
open TypedArrays.Order (Query)
open ArraySortPair (data)
open ArraySort (SortKey Keyer)
namespace Ordinary
set_option exponentiation.threshold 4096

def negative : Datum := .number (.ofInt (-1))
def changed : V := .primitive negative
def field : Properties.Fields :=
  {value := some changed, configurable := some false, writable := some true}
def desc :=
  let o := plain.put Properties.Field.value.key (.fresh changed)
  let o := o.put Properties.Field.configurable.key (.fresh (flag false))
  o.put Properties.Field.writable.key (.fresh (flag true))

def fresh := Arrays.build (some arrayProto) 3 []
def first := fresh.put (indexKey 0) (.fresh (data 2))
def second := first.put (indexKey 1) (.fresh (data 1))
def locked := second.put (indexKey 2) (.data changed true false false)

def withArray (o : Object) : Memory :=
  (ArraySortHooks.initial.setNode global desc).setNode source o

def operations : ArraySort.Ops State := {numeric.ops with range := ArrayBorrow.ops}
def plan : ArraySort.Plan := ⟨.sort,source,source,3,numeric.keyer⟩

structure Setup : Prop where
  create : Arrays.Constructs (some arrayProto) [data 3] (some fresh)
  write0 : ArrayBorrow.put (withArray fresh) source (indexKey 0) (data 2) =
    some (.normal (),withArray first)
  write1 : ArrayBorrow.put (withArray first) source (indexKey 1) (data 1) =
    some (.normal (),withArray second)
  method : ArraySortHooks.Reads (withArray second) source (key "sort") (.object methodId)
  captured : ArraySort.prepare operations (withArray second) numeric.request =
      some (.normal plan,withArray second)
  observed : ArraySort.Visits operations plan (withArray second) 0 []
    (.normal initial,withArray second) 3
  hole : second.own (indexKey 2) = none

theorem setup : Setup := by
  have captured : ArraySort.scan operations plan (withArray second) 0 [] 3 =
      some (.normal initial,withArray second) := by kernel_rfl
  obtain ⟨n,steps,_⟩ := ArraySort.scan_iff.mp captured
  have count : n = 3 := ArraySort.normal_count steps
  cases count
  exact ⟨.length rfl,rfl,rfl,checked_get rfl,rfl,steps,rfl⟩

def Lock (a b : Object) :=
  let h := withArray a
  ArraySortHooks.Reads h IteratorCells.Id.objectCtor (key "defineProperty")
    (.object ArraySortHooks.defineId) ∧
  Properties.Converts ArraySortHooks.hooks global h.nodes.length h {} Properties.order
    (.normal field,h) ∧
  Arrays.Element a 3 true (indexKey 2) field b

theorem lock : Lock second locked :=
  ⟨checked_get rfl,Properties.convert_iff.mp rfl,Arrays.element_iff.mp rfl⟩

theorem again : Lock locked locked :=
  ⟨checked_get rfl,Properties.convert_iff.mp rfl,Arrays.element_iff.mp rfl⟩

theorem calls {qs} (legal : Schedule qs) : Effects Lock second qs locked :=
  executed lock again legal


end Ordinary
end JsProof.Test262.ArraySortDelete
