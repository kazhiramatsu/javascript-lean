import Test262ArraySortDeleteProxy
import Test262ArraySortDeleteRead

/-!
No item is collected from the all-holes target. Thus no
comparison is needed. Sorting still performs both deletions, and
the ordinary target remains frozen and without a zero-index slot.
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
namespace Spy
open Iteration
set_option exponentiation.threshold 4096

structure TrapOrder : Prop where
  built : Arrays.Constructs (some arrayProto) [data 2] (some empty)
  frozen : Integrity.Holds .frozen holes
  inherited : ArraySortHooks.Reads fresh arrayProto (key "sort") (.object methodId)
  call : ArraySortHooks.Reads fresh methodId (key "call") (.object ArrayPrepare.callId)
  length : lookup fresh spy lengthKey = some (.normal (data 2),fresh)
  first : Proxies.Presence.Executed (handle false) fresh spy (indexKey 0) (.normal false,step1)
  another : Proxies.Presence.Executed (handle false) step1 spy (indexKey 1) (.normal false,step2)
  del0 : Proxies.Removal.Executed (handle true) step2 spy (indexKey 0) (.normal true,step3)
  del1 : Proxies.Removal.Executed (handle true) step3 spy (indexKey 1) (.normal true,finish)
  log0 : Pushed checks fresh (.primitive zero) step1
  log1 : Pushed checks step1 (str "1") step2
  log2 : Pushed deletions step2 (.primitive zero) step3
  log3 : Pushed deletions step3 (str "1") finish
  unchanged : finish.node source = some holes

theorem order_ok : TrapOrder := by
  refine ⟨.length rfl,Integrity.protect_holds ..,checked_get rfl,checked_get rfl,rfl,
    Proxies.Presence.run_iff.mp ?_,Proxies.Presence.run_iff.mp ?_,
    Proxies.Removal.run_iff.mp ?_,Proxies.Removal.run_iff.mp ?_,
    pushed ?_,pushed ?_,pushed ?_,pushed ?_,rfl⟩
  all_goals kernel_rfl

theorem captured :
    ArraySort.Visits operations plan fresh 0 [] (.normal [],step2) 2 := by
  have eq : ArraySort.scan operations plan fresh 0 [] 2 = some (.normal [],step2) := by kernel_rfl
  obtain ⟨n,steps,_⟩ := ArraySort.scan_iff.mp eq
  have size : n = 2 := ArraySort.normal_count steps
  cases size
  exact steps

theorem sorted : ArraySort.Executes operations fresh request (.normal (.object spy),finish) 2 := by
  have ordered : ArraySort.Ordered plan.key [] [] := ArraySort.sorted_iff.mp rfl
  have erased : ArrayRange.Steps operations.range step2 (ArraySort.script plan [])
      (.normal (),finish) := by
    apply ArrayRange.perform_iff.mp
    kernel_rfl
  exact .ordered rfl captured ordered erased

def compare (i : Nat) (xs : List Datum) :=
  let (j,h) := finish.allocate (literal (xs.map some))
  ArrayFlat.compare h (.object i) (.object j)

def Compared (i : Nat) (xs : List Datum) :=
  let (j,h) := finish.allocate (literal (xs.map some))
  ArrayFlat.EqualElements h (.object i) (.object j)

def check (p : Program) :=
  compare checks p.checks && compare deletions p.deletes && compare source p.original &&
  decide (p.key = ascii "0" ∧ p.inHoles = false)

structure Observed (p : Program) : Prop where
  trace : TrapOrder
  done : ArraySort.Executes operations fresh request (.normal (.object spy),finish) 2
  first : Compared checks p.checks
  second : Compared deletions p.deletes
  holes : Compared source p.original
  absent : Search finish source (.string p.key) finish.nodes.length none ∧ p.inHoles = false

theorem observed {p} (ok : check p = true) : Observed p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨left,right⟩,array⟩,membership⟩ := ok
  obtain ⟨eq,no⟩ := of_decide_eq_true membership
  refine ⟨order_ok,sorted,ArrayFlat.compared left,ArrayFlat.compared right,
    ArrayFlat.compared array,?_,no⟩
  rw [eq];exact search_iff.mpr rfl

end Spy
end JsProof.Test262.ArraySortDelete
