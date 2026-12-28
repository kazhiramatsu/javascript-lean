import Test262ArraySortHooksObserve

/-!
Collect the projected effects of SortIndexedProperties and the final
writeback phase in sequence. Unhandled callbacks are refusals. A normal
result is required to preserve the identity of the input array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortHooks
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

def request : ArraySort.Request := ⟨.sort,.object source,.undef⟩

def Program.run (p : Program) : Option Memory := do
  let h ← p.start
  guard (checkedField h source (key "sort") (.object methodId))
  let (.normal v,t) ← ArraySort.invoke p.ops h request 40 | none
  guard (decide (v = .object source ∧ t.extra.bad = false))
  guard (p.assertions.all (Observation.check t))
  return t

def Program.Completed (p : Program) (t : Memory) :=
  ∃ h n, p.Start h ∧ Reads h source (key "sort") (.object methodId) ∧
    ArraySort.Executes p.ops h request (.normal (.object source),t) n ∧
    t.extra.bad = false ∧ ∀ q ∈ p.assertions, q.Holds t

theorem completed {p : Program} {t} (ok : p.run = some t) : p.Completed t := by
  obtain ⟨h,beginning,ok⟩ := unpack ok
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨⟨status,u⟩,ran,ok⟩ := unpack ok
  cases status with
  | normal v =>
    obtain ⟨_,good,valid⟩ := unpack ok
    obtain ⟨_,checked,finish⟩ := unpack valid
    cases finish
    obtain ⟨rfl,ready⟩ := of_decide_eq_true (guarded good)
    obtain ⟨n,steps,_⟩ := ArraySort.invoke_iff.mp ran
    exact ⟨h,n,started beginning,checked_get (guarded method),steps,ready,
      all_checks (guarded checked)⟩
  | _ => cases ok

theorem phases {p : Program} {t} (ok : p.Completed t) :
    ∃ h plan first last items result,
      p.Start h ∧ ArraySort.prepare p.ops h request = some (.normal plan,first) ∧
      ArraySort.Visits p.ops plan first 0 [] (.normal items,last) plan.length ∧
      ArraySort.Ordered plan.key items result ∧ result.Perm items ∧
      ArrayRange.Steps p.ops.range last (ArraySort.script plan result) (.normal (),t) ∧
      (ArraySort.script plan result).length = plan.length ∧ plan.target = source := by
  obtain ⟨h,_,start,_,ran,_⟩ := ok
  obtain ⟨plan,first,last,xs,ys,began,reads,ordered,perm,writes,len,_,target⟩ :=
    ArraySort.normal_result ran
  exact ⟨h,plan,first,last,xs,ys,start,began,reads,ordered,perm,writes,len,
    Objects.Value.object.inj target.symm⟩
end JsProof.Test262.ArraySortHooks
