import FlowBufferBoundaryResize

/-! Preserve all distinct buffers on a resize. The special case for the
slot at address zero is the buffer boundary VM. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedResizeComposition
open Objects.Resizable (Block resize resized)
open Flow.Linear (Code effect)
open DataViewFlow (Trace)

def adjust (id n : Nat) (resources : Bool) : Code Block Bool := .read fun b =>
  if resources && decide (n ≤ b.maximum) then
    .write (resized id b n) (.done true)
  else .done false

theorem adjust_zero (n : Nat) (resources : Bool) :
    adjust 0 n resources = BufferBoundaryComposition.resizeBlock n resources := rfl

theorem adjust_effect (id n : Nat) (resources : Bool) (b : Block) :
    effect (adjust id n resources) b = some (resize id b n resources) := by
  rw [adjust,effect,resize]
  split <;> rfl

theorem adjust_iff {id n : Nat} {resources ok : Bool} {b t : Block} :
    Trace (adjust id n resources) b ok t ↔ Objects.Resizable.Resize id b n resources (ok,t) := by
  rw [Trace,Flow.Linear.trace_iff,adjust_effect,Option.some.injEq,Objects.Resizable.resize_iff]

end JsProof.Test262.TypedResizeComposition
