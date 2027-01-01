import FlowLinearChange
import FlowAsyncSlot
import Test262ModuleAsyncCallbacks

/-! Promise slots of the module. Resolve returns native promises
unchanged, queues thenable invocation or settles a new slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

abbrev Task := Code World
abbrev Command := Task Unit
abbrev changeSlot := @Flow.Linear.update World

def tasks : Flow.Linear.Projection ModuleAsync.Engine World :=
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
    store (settle id r) s = ModuleAsync.settle s id r :=
  AsyncTaskComposition.settled_eq tasks id r s

theorem listen_eq (id : Nat) (k : Reaction) (s : World) :
    store (listen id k) s = ModuleAsync.listen s id k :=
  AsyncTaskComposition.subscribed_eq tasks id k s

theorem started_eq (r : Outcome) (s : World) :
    effect (started r) s = ModuleAsync.started s r := by
  rw [started,AsyncTaskComposition.slot_eq,AsyncTaskComposition.settled_eq]
  rfl

theorem attach_eq (id : Nat) (k : Nat → Reaction) (s : World) :
    effect (attach id k) s = ModuleAsync.attach s id k := by
  rw [attach,AsyncTaskComposition.slot_eq,AsyncTaskComposition.subscribed_eq]
  rfl

def schedule (v : V) (m : ModuleAsync.Method) : Task Nat :=
  .read fun s =>
    let id := s.engine.fresh
    .write (ModuleAsync.alloc s) (.read fun t =>
      .write {t with engine := {t.engine with queue :=
        t.engine.queue ++ [(.callThen id m,.fulfilled v)]}} (.done id))

theorem schedule_eq (v : V) (m : ModuleAsync.Method) (s : World) :
    effect (schedule v m) s = some (ModuleAsync.scheduleThen s v m) := rfl

def resolve (v : V) : Task Nat :=
  match v with
  | .promise id => .done id
  | _ => .read fun s => match ModuleAsync.entity s v with
    | some (.callable m) => schedule v m
    | _ => started (.fulfilled v)

theorem resolve_eq (v : V) (s : World) : effect (resolve v) s = ModuleAsync.resolve s v := by
  cases v with
  | promise => rfl
  | object i =>
    rw [resolve,effect,ModuleAsync.resolve]
    cases ModuleAsync.entity s (.object i) with
    | none => exact started_eq _ _
    | some e => cases e <;> first | exact started_eq _ _ | rfl
    all_goals exact fun _ eq => nomatch eq
  | _ => exact started_eq _ _

end JsProof.Test262.ModuleAsyncComposition
