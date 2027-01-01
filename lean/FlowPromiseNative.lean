import FlowAsyncPromiseMethodChain
import FlowLinearStore
import FlowAsyncTaskStore

/-!
Synchronous Promise operations shared by the static and reactive clients.
Token allocation and slot allocation are separate actions. The resolution
and promise identity laws use the existing native resolution plans.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseNative
open PromiseMethod (World Pair Link Head Tag)
open PromiseMethodComposition (Small)
open Flow.Linear (Code effect expansion machine store)
open Flow (Runs)

def tasks : Flow.Linear.Projection (Async.State Tag) World :=
  Flow.Linear.projection World.tasks (fun w t => {w with tasks := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def grant : Small Pair :=
  .read fun w => .write w.issue <|
    (AsyncTaskComposition.operation tasks .alloc).bind fun _ => .done w.fresh

theorem grant_eq (w : World) :
    effect grant w = some (w.fresh,w.allocate) := rfl

variable {x : Small Unit} {s : World} {r : Option World}

theorem changed (h : PromiseMethodComposition.Changes x s r) :
    store x s = r := by
  cases eq : r with
  | none =>
    cases effectEq : store x s with
    | none => rfl
    | some t => cases eq.symm.trans (h.mp (Flow.Linear.store_iff.mpr effectEq))
  | some t => exact Flow.Linear.store_iff.mp (h.mpr eq)

theorem returned {A : Type} {x : Small A} {r : Option (A × World)}
    (h : PromiseMethodComposition.Gives x s r) : effect x s = r := by
  cases eq : r with
  | none =>
    cases made : effect x s with
    | none => rfl
    | some pair =>
      obtain ⟨v,t⟩ := pair
      cases eq.symm.trans (h.mp (Flow.Linear.runs_iff.mpr made))
  | some pair =>
    obtain ⟨v,t⟩ := pair
    exact Flow.Linear.runs_iff.mp (h.mpr eq)

abbrev attempt := PromiseMethodComposition.attempt

theorem attempt_eq (cap : Pair) (r : Async.Outcome) (s : World) :
    store (attempt cap r) s = s.attempt cap r :=
  changed (PromiseMethodComposition.attempt_exact ..)

theorem immediate_eq (b : Bool) (v : Async.Value) (s : World) :
    effect (PromiseMethodComposition.immediate b v) s = PromiseMethod.immediate s b v :=
  returned (PromiseMethodComposition.immediate_exact ..)

theorem head_eq (h : Head) (s : World) :
    effect (PromiseMethodComposition.start h) s = PromiseMethod.start s h :=
  returned (PromiseMethodComposition.start_exact ..)

def listen (src dest : Nat) (tag : Tag) : Small Unit :=
  (AsyncTaskComposition.operation tasks (.on src tag)).bind fun _ =>
    .read fun w => .write (w.log (.install src dest)) (.done ())

theorem listen_eq (src dest : Nat) (tag : Tag) (s : World) :
    store (listen src dest tag) s = s.listen src dest tag := by
  rw [listen,Flow.Linear.store_then,AsyncTaskComposition.operation_eq,World.listen]
  change ((s.tasks.subscribe src tag).map (tasks.put s) >>= _) = _
  cases s.tasks.subscribe src tag <;> rfl

end JsProof.Test262.PromiseNative
