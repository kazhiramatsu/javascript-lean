import FlowResizeConversionExact
import FlowTypedTransferRaw
import Test262TypedRABOriginConvert

/-! Select an exact byte clone for equal kinds and an element-wise
conversion otherwise. Even where the source allows a relational
byte function, the final contents are unique at every address. -/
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
open Flow.TypedTransfer (Cloned cloned_iff)
open TypedRABOrigin (Route)

def Transfer (src dst : Witness) (le : Bool) (shift n m : Nat) (h t : Bytes) :=
  Cloned src dst shift n m h t ∨
    (src.view.element ≠ dst.view.element ∧ Numeric src dst le shift 0 n h t)

theorem transfer_iff :
    Transfer src dst le shift n m h t ↔ Route src dst le shift n m h t := by
  rw [Transfer,cloned_iff,numeric_iff]
  constructor
  · exact fun h => h.elim Route.same (fun pair => .cast pair.1 pair.2)
  · intro h
    cases h with
    | same run => exact .inl run
    | cast diff run => exact .inr ⟨diff,run⟩

theorem same_program {x : Code Bytes Unit}
    (one : Trace x h () s) (two : Trace x h () t) : s = t :=
  (Prod.mk.inj (Option.some.inj ((Flow.Linear.trace_iff.mp one).symm.trans
    (Flow.Linear.trace_iff.mp two)))).2

theorem unique (one : Transfer src dst le shift n m h s)
    (two : Transfer src dst le shift n m h t) : Same s t := by
  rcases one with raw | ⟨diff,_,left,l,_⟩
  · rcases two with other | ⟨diff,_⟩
    · cases same_program raw.2.2.2.2 other.2.2.2.2
      exact TypedFill.identical _
    · exact (diff raw.1).elim
  · rcases two with raw | ⟨_,_,right,r,_⟩
    · exact (diff raw.1).elim
    · cases same_program left right
      exact fun id pos => (l id pos).symm.trans (r id pos)

theorem preserved (run : Transfer src dst le shift n m h t)
    {id : Nat} (other : id ≠ dst.view.buffer) (atByte : Nat) : t id atByte = h id atByte := by
  rcases run with raw | ⟨_,num⟩
  · exact (cloned_iff.mp raw).separate other _
  · have path := numeric_iff.mp num
    clear num
    suffices ∀ start {a b}, Converted src dst le shift start n a b →
        b id atByte = a id atByte from this _ path
    intro _ _ _ ok
    clear path
    induction ok with
    | done => rfl
    | next _ _ write _ ih => exact ih.trans (write.outside _ _ (.inl other))

end JsProof.Test262.ResizeConversion
