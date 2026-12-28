import Test262ArrayConcatProxyHooks

/-!
Spreadability consults the symbol before asking IsArray. A revocation
inside the get trap is visible to the latter. The maximum safe length is
accepted in isolation and rejected on a nonempty prefix before any copy.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProxy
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads)
open Proxies (Link)


def Registry.get (a : Registry) (h : Memory) (i : Nat) (k : Key) :=
  Proxies.Chain.read a.hooks ArrayCopy.inactive k (.object i) 24 h i

def Registry.isArray (a : Registry) (h : Memory) (i : Nat) :=
  Proxies.Chain.isArray a.hooks a.brand h 24 i

def Registry.ops (a : Registry) : ArrayConcat.Ops State :=
  let o := ArrayConcatItems.build a.isArray ArrayCopy.inactive
  let b := o.range.edit.base
  let view := {b with get:=a.get,has:=fun h i k =>
    if i = source then b.has h i k else none}
  {o with range:={o.range with edit:={o.range.edit with base:=view}}}

variable {a : Registry} {h t : Memory} {i n : Nat}

theorem before_lookup (dead : a.link h i = .revoked) :
    a.get h i spreadKey = some (.typeError,h) ∧
    ArrayConcat.segment a.ops h (.object i) = some (.typeError,h) := by
  have read : a.get h i spreadKey = some (.typeError,h) :=
    (Proxies.Chain.revoked (hooks:=a.hooks) (h:=h) (i:=i) (depth:=23)
      (k:=spreadKey) (receiver:=.object i) (call:=ArrayCopy.inactive) (brand:=a.brand) dead).2
  refine ⟨read,?_⟩
  have same : a.ops.range.edit.base.get h i (.symbol a.ops.spreadSymbol) = some (.typeError,h) := read
  rw [ArrayConcat.segment,ArrayConcat.spreadable,same]
  rfl

theorem after_lookup (seen : a.get h i spreadKey = some (.normal .undef,t))
    (dead : a.link t i = .revoked) :
    a.isArray t i = some (.typeError,t) ∧
    ArrayConcat.segment a.ops h (.object i) = some (.typeError,t) := by
  have brand : a.isArray t i = some (.typeError,t) :=
    (Proxies.Chain.revoked (hooks:=a.hooks) (h:=t) (i:=i) (depth:=23)
      (k:=spreadKey) (receiver:=.object i) (call:=ArrayCopy.inactive) (brand:=a.brand) dead).1
  have flag := (ArrayConcat.default_brand (ops:=a.ops) (h:=h) (i:=i) (t:=t) seen).trans brand
  refine ⟨brand,?_⟩
  rw [ArrayConcat.segment,flag]
  rfl

theorem overflow_before_indices
    (spreadable : ArrayConcat.spreadable a.ops h i = some (.normal true,h))
    (len : a.get h i lengthKey = some (.normal maximum,t))
    (positive : 0 < n) (target : Nat) (rest : List V) :
    ArrayConcat.Visits a.ops target h n (.object i :: rest) (.typeError,t) n := by
  have size : ArrayEdit.measure a.ops.range.edit h i =
      some (.normal (ArraySearch.truncate (.ofNat ArraySearch.limit)),t) := by
    rw [ArrayEdit.measured (size:=maximum) (t:=t) len]
    rfl
  have decision := ArrayConcat.measured spreadable size
  rw [ArraySearch.length_nat (Nat.le_refl _)] at decision
  apply ArrayConcat.Visits.typeError
  apply ArrayConcat.overflow decision
  change ArraySearch.limit < n + ArraySearch.limit
  rw [Nat.add_comm n]
  exact Nat.lt_add_of_pos_right positive
end JsProof.Test262.ArrayConcatProxy
