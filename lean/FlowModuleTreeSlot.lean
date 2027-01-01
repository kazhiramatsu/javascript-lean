import FlowLinearChange
import FlowAsyncSlot
import Test262ModuleTreeJobs

/-! Capability records, subscriptions and immediate resolutions share the
same fresh slot operations as direct module evaluation. A suspension
retains the exact instruction suffix in the enqueued reaction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleTreeComposition
open ModuleTree (World Reaction Job Frame Write Input Instr Source)
open ModuleAsync (V Outcome normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq sequence resume modify_eq)


abbrev Task := Code World
abbrev Command := Task Unit
abbrev changeSlot := @Flow.Linear.update World

def tasks : Flow.Linear.Projection ModuleTree.Engine World :=
  Flow.Linear.projection World.engine (fun s t => {s with engine := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def settle (id : Nat) (r : Outcome) : Command :=
  AsyncTaskComposition.operation tasks (.settle id r)

def listen (id : Nat) (k : Reaction) : Command :=
  AsyncTaskComposition.operation tasks (.on id k)

def started (r : Outcome) : Task Nat := AsyncTaskComposition.slot tasks (.settle · r)

def attach (id : Nat) (k : Nat → Reaction) : Task Nat :=
  AsyncTaskComposition.slot tasks (fun child => .on id (k child))

theorem settle_eq (id : Nat) (r : Outcome) (s : World) :
    store (settle id r) s = ModuleTree.settle s id r :=
  AsyncTaskComposition.settled_eq tasks id r s

theorem listen_eq (id : Nat) (k : Reaction) (s : World) :
    store (listen id k) s = ModuleTree.listen s id k :=
  AsyncTaskComposition.subscribed_eq tasks id k s

theorem started_eq (r : Outcome) (s : World) :
    effect (started r) s = ModuleTree.immediate s r := by
  rw [started,AsyncTaskComposition.slot_eq,AsyncTaskComposition.settled_eq]
  rfl

theorem attach_eq (id : Nat) (k : Nat → Reaction) (s : World) :
    effect (attach id k) s = ModuleTree.subscribe s id k := by
  rw [attach,AsyncTaskComposition.slot_eq,AsyncTaskComposition.subscribed_eq]
  rfl


def resolve : V → Task Nat
  | .promise id => .done id
  | .scalar v => started (.fulfilled (.scalar v))
  | _ => .blocked "unsupported tree promise operand"

def pause (f : Frame) (v : V) (k : Write) : Command :=
  (resolve v).bind fun id =>
    (listen id (.resume f k)).bind fun _ =>
      Flow.Linear.modify fun s => ModuleTree.log s (.pause f.owner.name id)

def capability (src : Source) : Task (Option Nat) :=
  if !src.hasTLA then .done none
  else (AsyncTaskComposition.slot tasks (fun i => .on i (.fulfilled src.name))).bind fun id => .done (some id)

theorem resolve_eq (v : V) (s : World) : effect (resolve v) s = ModuleTree.resolve s v := by
  cases v <;> first | rfl | exact started_eq _ _

theorem pause_eq (f : Frame) (v : V) (k : Write) (s : World) :
    store (pause f v k) s = ModuleTree.pause s f v k := by
  rw [pause,store_bind,resolve_eq]
  unfold ModuleTree.pause
  cases ModuleTree.resolve s v with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_then,listen_eq]; rfl

theorem capability_eq (src : Source) (s : World) :
    effect (capability src) s = ModuleTree.capability s src := by
  rw [capability,ModuleTree.capability]
  cases src.hasTLA with
  | false => rfl
  | true =>
    change effect ((AsyncTaskComposition.slot tasks (fun i => .on i (.fulfilled src.name))).bind _) s = _
    rw [sequence,AsyncTaskComposition.slot_eq,AsyncTaskComposition.subscribed_eq]
    change ((do let w ← ModuleTree.listen (ModuleTree.allocate s) s.engine.fresh (.fulfilled src.name)
                return (s.engine.fresh,w)) >>= _) = _
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases ModuleTree.listen (ModuleTree.allocate s) s.engine.fresh (.fulfilled src.name) <;> rfl

end JsProof.Test262.ModuleTreeComposition
