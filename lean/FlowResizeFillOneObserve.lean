import FlowResizeFillOneSetup
import FlowTypedIndexQuery

/-! Every assertion reads a fresh descriptor from the exact byte
snapshot. A missing lane cannot satisfy a numeric comparison. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFillOne
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABFillOne (layout receiver edit initial grown origin beforeWrite count scalar request)
open GeneratorMeta (num)
open IteratorSearch (start update)
variable {p : TypedRABFillOne.Program} {le : Bool}
open TypedArrayIndex (Snapshot)
open TypedArrayIndexComposition (descriptor descriptor_eq)
open TypedRABFillOne (Seen Observed)
variable {a : Snapshot} {i x : Nat} {xs : List Nat}

theorem seen_iff :
    Trace (descriptor a (.ofNat i)) () (some (.fresh (num x))) () ↔ Seen a i x := by
  rw [Trace,Flow.Linear.Query.trace,descriptor_eq,Option.some.injEq]

def observe (a : Snapshot) (i : Nat) : List Nat → Code Unit Unit
  | [] => .done ()
  | x::xs => (descriptor a (.ofNat i)).bind fun d =>
      require (d = some (.fresh (num x))) (observe a (i+1) xs)

theorem observed_iff : Trace (observe a i xs) () () () ↔ Observed a i xs := by
  constructor
  · induction xs generalizing i with
    | nil => exact fun _ => .done
    | cons x xs ih =>
      rw [Trace,Flow.VM.execution_iff,observe,Runs.bind_iff]
      rintro ⟨d,⟨⟩,first,next⟩
      obtain ⟨rfl,tail⟩ := require_iff.mp next
      exact .next (seen_iff.mp (Flow.VM.execution_iff.mpr first)) (ih (Flow.VM.execution_iff.mpr tail))
  · intro steps
    induction steps with
    | done => exact Flow.VM.execution_iff.mpr .done
    | next first _ ih =>
      exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨_,(),
        Flow.VM.execution_iff.mp (seen_iff.mpr first),
        require_iff.mpr ⟨rfl,Flow.VM.execution_iff.mp ih⟩⟩)

end JsProof.Test262.ResizeFillOne
