import FlowResizeConversionLane

/-! Relational stores are extensional for nonempty transfers. With
zero elements there is no store to mediate that equivalence, so
retain actual equality of the source and target memory. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeConversion
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (lane)
open Objects.DataViews (Bytes)
open TypedRABOrigin (Converted)
open TypedArrayResize (format)
open TypedCtorCopy (readAt)
open TypedCtorCopyComposition (same_read)
open TypedFill (Same)
open Flow.Linear (Code machine fetch fetch_runs)
open Flow (Runs)
open DataViewFlow (Trace)
variable {src dst : Witness} {le : Bool} {i n m shift : Nat} {h k s t : Bytes}

theorem rebind (ok : Converted src dst le shift i n h k)
    (same : Same k t) (empty : n = 0 → k = t) :
    Converted src dst le shift i n h t := by
  induction ok with
  | done => cases empty rfl;exact .done
  | @next i h x word nan u m z read enc write rest ih =>
    cases m with
    | succ m => exact .next read enc write (ih same (fun no => nomatch no))
    | zero =>
      cases rest
      refine .next read enc ?_ .done
      exact ⟨fun j lt => (same _ _).symm.trans (write.inside j lt),
        fun id pos off => (same _ _).symm.trans (write.outside id pos off)⟩

def Numeric (src dst : Witness) (le : Bool) (shift i n : Nat) (h t : Bytes) :=
  ∃ k, Trace (convert src dst le shift i n) h () k ∧ Same k t ∧ (n = 0 → k = t)

theorem numeric_iff :
    Numeric src dst le shift i n h t ↔ Converted src dst le shift i n h t := by
  constructor
  · rintro ⟨k,ran,same,empty⟩
    exact rebind (converted (Flow.VM.execution_iff.mp ran)) same empty
  · intro ok
    obtain ⟨k,ran,same⟩ := realize ok (TypedFill.identical _)
    refine ⟨k,Flow.VM.execution_iff.mpr ran,same,?_⟩
    intro zero
    subst n
    cases ok
    change Runs machine (.done ()) h () k at ran
    exact (Runs.done_iff.mp ran).2.symm

theorem start :
    Numeric src dst le 0 i n h t ↔ TypedCtorCopy.Converted src dst le i n h t := by
  rw [numeric_iff,offset_iff]
  have base : atOffset dst 0 = dst := by
    unfold atOffset
    rw [Nat.zero_mul]
    rfl
  rw [base]

end JsProof.Test262.ResizeConversion
