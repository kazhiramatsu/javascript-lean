import Test262ArraySortAbortCalls

/-!
The first or third comparison stops every admissible schedule
satisfying the threshold. No later call or destination write follows
the thrown completion. Every ready input admits at least one such
list of potential pairs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortAbort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get methodId)
open ArrayPrepare (callId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed Large active trace)
open TypedArrays.Order (Query)
open TypedArrays.Order.Abort (issue)

theorem invoke_third {xs : List V} {qs : List Query} (valid : Tame xs)
    (accepted : ∀ q ∈ qs, q.1 ∈ xs ∧ q.2 ∈ xs ∧ q.1 ≠ .undef ∧ q.2 ≠ .undef)
    (room : 3 ≤ qs.length) :
    Invoked .third (.ofNat 0) qs ((qs.take 3).map issue) (.ofNat 3) := by
  match qs with
  | [] => cases room
  | [_] => exact False.elim ((by decide : ¬ 3 ≤ 1) room)
  | [_,_] => exact False.elim ((by decide : ¬ 3 ≤ 2) room)
  | a::b::c::tail =>
    obtain ⟨ha,ha',da,da'⟩ := accepted a (.head _)
    obtain ⟨hb,hb',db,db'⟩ := accepted b (.tail _ (.head _))
    obtain ⟨_,aa⟩ := valid _ ha _ ha' da da'
    obtain ⟨_,bb⟩ := valid _ hb _ hb' db db'
    exact .more (q:=a) (one aa) (.more (q:=b) (two bb) (.last (third c)))

theorem scheduled {b : Body} {xs : List V} (ok : b.ready xs = true) : b.Scheduled xs := by
  obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x,inList,defined⟩ := hasItem_ok yes
  refine ⟨ArraySort.Abort.possible inList defined _,ArraySort.Abort.threshold_iff _,?_⟩
  intro qs room
  rw [room.stops]
  have bound := room.2
  have all := ArraySort.Abort.valid room.1
  cases b with
  | direct =>
    generalize active qs = us at bound ⊢
    cases us with
    | nil => cases bound
    | cons x _ => exact .last (direct x)
  | first =>
    generalize active qs = us at bound ⊢
    cases us with
    | nil => cases bound
    | cons x _ => exact .last (first x)
  | third =>
    rw [ite_eq_left rfl] at rest
    exact invoke_third (tame rest) all bound

theorem no_empty (b : Body) (xs : List V) :
    Allowed xs [] ∧ ¬Large (b.before+1) xs [] ∧
      (trace (b.before+1) []).completion ≠ .testError := by
  refine ⟨(fun _ h => nomatch h),fun h => Nat.not_succ_le_zero _ h.2,?_⟩
  intro h
  exact Nat.not_succ_le_zero _ ((ArraySort.Abort.threshold_iff _ _).mp h)

end JsProof.Test262.ArraySortAbort
