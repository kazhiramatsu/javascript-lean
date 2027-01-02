import FlowResizeBoundNumber

/-! Both argument expressions are evaluated at the call site. The
constructor VM may reject a misaligned byte offset before ToIndex
on an explicitly supplied element count. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBound
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABBound (Form Exact Attempt backing live projected)
open TypedArrayStates (bufferId targetId)
open TypedCtorBufferComposition (invoke invoke_iff enter enter_iff)
variable {e : Element} {w n i : Nat} {f : Form} {q : Attempt} {p : TypedRABBound.Program}

structure Applies (q : Attempt) (e : Element) (n : Nat) : Prop where
  initial : ∀ target, Trace (enter (some target) (.object bufferId)) (live n)
    (.ok (.input bufferId)) (live n)
  first : Trace (check e.bytes q.offset) () () ()
  count : ∀ x, q.count = some x → Trace (check e.bytes x) () () ()
  outcome : Trace (invoke e (backing n) (q.call e.bytes)) (live n)
    (.error (q.cause e.bytes)) (live n)
  error : (q.cause e.bytes).error = .rangeError

theorem applies_iff : Applies q e n ↔ q.Applies e n := by
  constructor
  · intro a
    obtain ⟨_,converted,failed⟩ := invoke_iff.mp a.outcome
    exact ⟨fun i => (enter_iff.mp (a.initial i)).1,checked_iff.mp a.first,
      fun x eq => checked_iff.mp (a.count x eq),converted,failed,a.error⟩
  · intro a
    exact ⟨fun i => enter_iff.mpr ⟨a.initial i,rfl⟩,checked_iff.mpr a.first,
      fun x eq => checked_iff.mpr (a.countExpression x eq),
      invoke_iff.mpr ⟨a.initial _,a.argument,a.outcome⟩,a.error⟩

end JsProof.Test262.ResizeBound
