import Test262ArraySortDeleteObserve
import Test262ArraySortDeleteLocked
import Test262ArraySortDeleteTrap

/-!
Conditional diagnostic. Require the host to supply Proxy and a
resizable ArrayBuffer with enough resources. No comparison schedule
is assumed for the frozen proxy. For modified receivers, separate
the order-independent abrupt result and increasing-order assertions.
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

def verify (p : Program) :=
  decide (p.bound = 256 ∧ p.tracked = View.results true) &&
    Spy.check p && Ordinary.accepts true p.ordinary

structure Passed (p : Program) : Prop where
  bound : p.bound = 256
  possible : ∃ qs, Schedule qs
  tested : View.Probe
  typed : View.Both
  expected : View.Verified p.tracked
  traps : Spy.Observed p
  start : Ordinary.Setup
  change : ∀ qs, Schedule qs → Effects Ordinary.Lock Ordinary.second qs Ordinary.locked
  writes : ∀ up, Ordinary.Failed up
  order : ArraySort.Ordered numeric.keyer initial (values true)
  checked : Ordinary.Equal true p.ordinary

theorem sound {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨input,proxy⟩,array⟩ := ok
  obtain ⟨cap,expected⟩ := of_decide_eq_true input
  exact ⟨cap,⟨_,possible⟩,View.probe,View.both,expected.symm ▸ View.observed,
    Spy.observed proxy,Ordinary.setup,fun _ legal => Ordinary.calls legal,
    Ordinary.failed,ascending,Ordinary.compared array⟩

end JsProof.Test262.ArraySortDelete
