import Test262ArrayCopyRealm

/-!
Use the existing stable sort relation for the default pure comparison.
Each other method executes its full dense action list. A successful
return must be a fresh array with the ordinary Array prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopy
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

def defaultKey : ArraySort.Keyer
  | .primitive .undef => some .undef
  | v => (ObjectBox.text v).map ArraySort.SortKey.text

def sorting (ops : ArrayRange.Ops State) : ArraySort.Ops State where
  range := ops
  comparison _ v := if v = .undef then some (some defaultKey) else none

def invoke (ops : ArrayRange.Ops State) (h : Memory) (m : Method) (receiver : V)
    (args : List V) : Option Reply :=
  match m.range with
  | some method => ArrayRange.invoke ops h ⟨method,receiver,args⟩ 16
  | none => if args.isEmpty then
      ArraySort.invoke (sorting ops) h ⟨.toSorted,receiver,.undef⟩ 16
    else none

def Invoked (ops : ArrayRange.Ops State) (h : Memory) (m : Method) (receiver : V)
    (args : List V) (out : Reply) :=
  match m.range with
  | some method => ∃ n, ArrayRange.Executes ops h ⟨method,receiver,args⟩ out n ∧ n ≤ 16
  | none => args = [] ∧
      ∃ n, ArraySort.Executes (sorting ops) h ⟨.toSorted,receiver,.undef⟩ out n ∧ n ≤ 16

def Call.values (c : Call) := c.args.map Value.primitive

def arrayResult (h : Memory) (i : ObjectId) (t : Memory) :=
  decide (h.node i = none) && (t.node i).any fun o =>
    decide (o.prototype = some arrayProto) && (Arrays.lengthOf o).isSome

def normal (ops : ArrayRange.Ops State) (h : Memory) (c : Call) (receiver : V) :
    Option (ObjectId × Memory) := do
  let (.normal (.object i),t) ← invoke ops h c.method receiver c.values | none
  guard (!t.extra.bad && arrayResult h i t)
  return (i,t)

def Produced (ops : ArrayRange.Ops State) (h : Memory) (c : Call) (receiver : V)
    (i : ObjectId) (t : Memory) :=
  Invoked ops h c.method receiver c.values (.normal (.object i),t) ∧
    t.extra.bad = false ∧ arrayResult h i t = true

variable {ops : ArrayRange.Ops State} {h t : Memory} {c : Call} {receiver : V}
  {m : Method} {args : List V} {out : Reply} {i : ObjectId}

theorem invoke_iff : invoke ops h m receiver args = some out ↔ Invoked ops h m receiver args out := by
  unfold invoke Invoked
  cases m.range with
  | some => exact ArrayRange.invoke_iff
  | none =>
    cases args with
    | nil =>
      exact ⟨fun ok => ⟨rfl,ArraySort.invoke_iff.mp ok⟩,fun ok => ArraySort.invoke_iff.mpr ok.2⟩
    | cons => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩

theorem normal_iff : normal ops h c receiver = some (i,t) ↔ Produced ops h c receiver i t := by
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,ran,rest⟩ := unpack ok
    cases status with
    | normal v =>
      cases v with
      | object =>
        obtain ⟨_,test,last⟩ := unpack rest
        cases last
        obtain ⟨valid,fresh⟩ := Bool.and_eq_true_iff.mp (guarded test)
        exact ⟨invoke_iff.mp ran,by simpa only [Bool.not_eq_true'] using valid,fresh⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨ran,valid,fresh⟩
    exact repack (invoke_iff.mpr ran) (repack (GeneratorMeta.entrust
      (Bool.and_eq_true_iff.mpr ⟨by rw [valid];rfl,fresh⟩)) rfl)

theorem identity (ok : Produced ops h c receiver i t) :
    h.node i = none ∧ ∃ o, t.node i = some o ∧ o.prototype = some arrayProto := by
  obtain ⟨fresh,present⟩ := Bool.and_eq_true_iff.mp ok.2.2
  refine ⟨of_decide_eq_true fresh,?_⟩
  cases node : t.node i with
  | none => rw [node] at present; cases present
  | some o =>
    rw [node] at present
    exact ⟨_,rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp present).1⟩
end JsProof.Test262.ArrayCopy
