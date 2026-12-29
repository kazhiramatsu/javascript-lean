import Test262ArrayWithLimitsRead

/-!
The ordinary caller captures length from the fresh source. ToIntegerOrInfinity
precedes index selection. Only the miss branch constructs a RangeError here,
without allocating a result or reading any element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayWithLimits
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take number Reader)
open ArrayPrepare.Read (raises)
open IteratorCells (Memory literal plain Elements)
open IteratorCells.Id (source arrayProto)
open TypedPowerLimit (Index target answer)
open ArraySearch (truncate toLength)
open Objects.Compound.Power (Engine ExactAt)

open ArrayPrepare (rangeProto exception)
open Iteration

def ops := ArrayCopy.range .plain ArrayCopy.inactive

def Call.heap (c : Call) := ArrayCopy.initial .replaced (literal c.xs) plain plain

def Call.request (c : Call) (n : Number) : ArrayRange.Request :=
  ⟨.withIndex,.object source,[.primitive (.number n),.primitive (.number c.value)]⟩

def Call.initial (c : Call) :=
  ArrayCopy.method .replaced c.heap source &&
  decide (c.xs.length ≤ Arrays.maxLength) &&
  ArrayThis.checkedField c.heap source Assign.lengthKey (ArrayFrom.index c.xs.length)

structure Located (c : Call) : Prop where
  lookup : Get ArrayCopy.inactive c.heap source (key "with") (.object source)
    c.heap.nodes.length (.normal (.object ArrayThis.methodId),c.heap)
  small : c.xs.length ≤ Arrays.maxLength
  read : ArrayEdit.measure ops.edit c.heap source =
    some (.normal (.natural c.xs.length),c.heap)

variable {c : Call}

theorem located (ok : c.initial = true) : Located c := by
  rw [Call.initial,Bool.and_eq_true,Bool.and_eq_true] at ok
  have small := of_decide_eq_true ok.1.2
  have measured : ops.edit.base.get c.heap source Assign.lengthKey =
      some (.normal (ArrayFrom.index c.xs.length),c.heap) :=
    get_iff.mp (Indexed.get_data (of_decide_eq_true ok.2) ArrayCopy.inactive)
  refine ⟨Indexed.get_data (of_decide_eq_true ok.1.1) _,small,?_⟩
  rw [ArrayEdit.measure,measured]
  change some (Objects.Completion.normal (truncate (Number.ofNat c.xs.length)),c.heap) = _
  rw [ArraySearch.trunc_nat (Nat.le_trans small (by decide))]

theorem Located.prepare (h : Located c) (n : Number) :
    ArrayRange.prepare ops c.heap (c.request n) =
      ArrayRange.replace ops c.heap source c.xs.length (truncate n) (.primitive (.number c.value)) := by
  rw [ArrayRange.captured (i:=source) (t:=c.heap) (by rfl) h.read]
  have bounded : c.xs.length ≤ ArraySearch.limit := Nat.le_trans h.small (by decide)
  rw [toLength,Nat.min_eq_left bounded]
  rfl

def Call.error (c : Call) : ArrayCopy.Reply :=
  let (e,t) := exception rangeProto c.heap
  (.throwValue e,t)

def Call.outside (c : Call) (n : Number) := ArrayRange.index c.xs.length (truncate n) = none

theorem Located.error_iff (h : Located c) (n : Number) :
    ArrayRange.prepare ops c.heap (c.request n) =
      some (.throwValue (exception rangeProto c.heap).1,(exception rangeProto c.heap).2) ↔
    c.outside n := by
  rw [h.prepare,Call.outside]
  constructor
  · intro raised
    cases index : ArrayRange.index c.xs.length (truncate n) with
    | none => rfl
    | some k =>
      obtain ⟨_,fresh,_⟩ := ArrayCopy.fresh_array c.heap h.small
      rw [ArrayRange.replaced index fresh] at raised
      cases raised
  · intro miss
    exact (ArrayRange.outside (ops:=ops) miss rfl).2

theorem Located.failed (h : Located c) {n : Number} (bad : c.outside n) :
    ArrayRange.Executes ops c.heap (c.request n) c.error 0 ∧
    ∃ i, c.heap.node i = none ∧ c.error.1 = .throwValue (.object i) ∧
      c.error.2.node i = some {prototype:=some rangeProto} ∧
      ∀ j o, c.heap.node j = some o → c.error.2.node j = some o := by
  obtain ⟨i,id,fresh,ident,same⟩ := ArrayPrepare.exception_fresh rangeProto c.heap
  exact ⟨.thrown ((h.error_iff n).mpr bad),i,fresh,congrArg Objects.Completion.throwValue id,ident,same⟩

end JsProof.Test262.ArrayWithLimits
