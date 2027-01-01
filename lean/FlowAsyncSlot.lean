import FlowAsyncTaskStore

/-! Shared allocation protocol for modules. Both creating a settled
promise and attaching a reaction reserve a fresh slot first. The host
state outside the selected task component is preserved. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.AsyncTaskComposition
open Flow.Linear (Code Projection effect store)

variable {W K : Type} (l : Projection (Async.State K) W)

def slot (k : Nat → AsyncEdge.Op K) : Code W Nat :=
  .read fun s =>
    let id := (l.view s).fresh
    (operation l .alloc).bind fun _ =>
      (operation l (k id)).bind fun _ => .done id

theorem alloc_eq (s : W) : store (operation l .alloc) s = some (l.put s (l.view s).alloc) := by
  rw [operation_eq]; rfl

theorem slot_eq (k : Nat → AsyncEdge.Op K) (s : W) :
    effect (slot l k) s = do
      let t ← store (operation l (k (l.view s).fresh)) (l.put s (l.view s).alloc)
      return ((l.view s).fresh,t) := by
  rw [slot,effect]
  dsimp only
  rw [Flow.Linear.resume,alloc_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.resume]; rfl

theorem settled_eq (id : Nat) (r : Async.Outcome) (s : W) :
    store (operation l (.settle id r)) s =
      (do let engine ← (l.view s).settle id r
          return l.put s engine) := by
  rw [operation_eq]
  change ((l.view s).settle id r).map _ = _
  cases (l.view s).settle id r <;> rfl

theorem subscribed_eq (id : Nat) (r : K) (s : W) :
    store (operation l (.on id r)) s =
      (do let engine ← (l.view s).subscribe id r
          return l.put s engine) := by
  rw [operation_eq]
  change ((l.view s).subscribe id r).map _ = _
  cases (l.view s).subscribe id r <;> rfl

end JsProof.Test262.AsyncTaskComposition
