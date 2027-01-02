import FlowResizeSpanCast
import FlowTypedResizeBlock

/-! Convert a requested byte length, then resize the incoming block.
The successor is retained as an output, including its allocation
limit, zero-filled growth and bytes belonging to other buffers. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSpan
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Window (Request Method Span Prepared)
open Objects.Resizable (Block)
open IteratorResize (Region Buffer extent written)
open IteratorResizeCallback (State Memory cells)
open IteratorSearch (Edit argument update)
open TypedRABSpan (Side Piece ops request cut)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Edit}
  {m : Method} {p : Side} {b t : Block} {c : Piece} {n : Nat}
open Objects.DataViews (toIndex)
open TypedResizeComposition (adjust adjust_iff)
variable {id : Nat} {prior : Option Nat}

def change (id n : Nat) : Code Block Unit :=
  match toIndex (.ofNat n) with
  | .error _ => .blocked "invalid byte count"
  | .ok k =>
    require (k = n) <| (adjust id k true).bind fun ok =>
      require (ok = true) (.done ())

theorem change_iff : Trace (change id n) b () t ↔
    toIndex (.ofNat n) = .ok n ∧ Objects.Resizable.Resize id b n true (true,t) := by
  rw [change,Trace,Flow.VM.execution_iff]
  cases toIndex (.ofNat n) with
  | error => exact ⟨fun h => (by cases h),fun h => nomatch h.1⟩
  | ok k =>
    rw [require_iff,Runs.bind_iff,Except.ok.injEq]
    constructor
    · rintro ⟨rfl,out,u,ran,done⟩
      obtain ⟨rfl,last⟩ := require_iff.mp done
      cases last
      exact ⟨rfl,adjust_iff.mp (Flow.VM.execution_iff.mpr ran)⟩
    · rintro ⟨rfl,ok⟩
      exact ⟨rfl,true,t,Flow.VM.execution_iff.mp (adjust_iff.mpr ok),
        require_iff.mpr ⟨rfl,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩⟩

def before (e : Element) : Option Nat → Code Block Unit
  | none => .done ()
  | some count => change 0 (count*e.bytes)

theorem before_iff :
    Trace (before e prior) b () t ↔ TypedRABSpan.Prior e b t prior := by
  cases prior with
  | none =>
    rw [before,Trace,Flow.VM.execution_iff,Runs.done_iff,and_iff_right rfl]
    exact eq_comm
  | some => exact change_iff

end JsProof.Test262.ResizeSpan
