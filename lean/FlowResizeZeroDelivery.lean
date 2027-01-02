import FlowTypedWindowNative
import FlowTypedSliceCastCopy
import FlowTypedArrayConcreteCreate
import Test262TypedRABZero

/-! Same-kind copies and cross-kind conversion loops both transfer
zero cells after the shrink. A result of positive length is compared
with a separate reference allocation of that length. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeZero
open TypedRABZero (Choice source which)
open TypedSpecies (Memory sourceBuffer resultId selection)
open TypedSpeciesComposition (fire dispatches)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e k : Element} {le own : Bool} {n i x : Nat} {c : Choice}
  {b t : Block} {h u : Bytes}
open TypedRABZero (moved span output compared zeroes reference)
open TypedWindowComposition (Clone clone_iff)
open TypedSliceCastComposition (Round round_iff)
open TypedArrayInstances (initial)
open TypedArrayConcreteComposition (create create_iff)

def NoTransfer (e k : Element) (n i : Nat) (le : Bool) (h : Bytes) :=
  if n-i = 0 then moved e k n i = .empty (fresh k (n-i))
  else
    moved e k n i = .copy (fresh k (n-i)) (source e 0) i 0 ∧
    if k = e then
      Clone (source e 0) (fresh k (n-i)) ((span n i).clipped 0) (output h) (output h)
    else Round (source e 0) (fresh k (n-i)) le 0 [] (output h) (output h)

theorem no_transfer_iff :
    NoTransfer e k n i le h ↔ TypedRABZero.NoTransfer e k n i le h := by
  unfold NoTransfer TypedRABZero.NoTransfer
  by_cases cut : n-i = 0
  · rw [ite_eq_left cut,ite_eq_left cut]
  · rw [ite_eq_right cut,ite_eq_right cut]
    apply and_congr Iff.rfl
    by_cases kinds : k = e
    · rw [ite_eq_left kinds,ite_eq_left kinds,clone_iff]
    · rw [ite_eq_right kinds,ite_eq_right kinds,round_iff]

def Allocated (k : Element) (n : Nat) (s : TypedArrayBrands.Store) :=
  Trace (create (fun _ _ _ h => (.typeError,h)) k n) s () (s.withArray k n)

theorem allocated_iff {s : TypedArrayBrands.Store} :
    Allocated k n s ↔ TypedArrayInstances.Created k n s :=
  Flow.VM.execution_iff.trans (create_iff.trans (and_iff_left rfl))

structure Equal (k : Element) (n : Nat) (le : Bool) (h : Bytes) : Prop where
  result : Allocated k n initial
  expected : Allocated k n (initial.withArray k n)
  separate : (fresh k n).id ≠ (reference k n).id ∧
    (fresh k n).view.buffer ≠ (reference k n).view.buffer
  lengths : (fresh k n).length = some n ∧ (reference k n).length = some n
  seen : TypedStorage.Indexed (fresh k n) le (compared h) (zeroes k n)
  asserted : TypedStorage.Indexed (reference k n) le (compared h) (zeroes k n)

theorem equal_iff : Equal k n le h ↔ TypedRABZero.Equal k n le h :=
  ⟨fun a => ⟨allocated_iff.mp a.result,allocated_iff.mp a.expected,a.separate,
    a.lengths,TypedStorage.indexed_iff.mp a.seen,TypedStorage.indexed_iff.mp a.asserted⟩,
   fun a => ⟨allocated_iff.mpr a.result,allocated_iff.mpr a.expected,a.separate,
    a.lengths,TypedStorage.indexed_iff.mpr a.seen,TypedStorage.indexed_iff.mpr a.asserted⟩⟩

end JsProof.Test262.ResizeZero
