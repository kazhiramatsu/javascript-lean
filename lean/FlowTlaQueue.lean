import FlowAsyncSlot
import FlowLinearFrame
import FlowLinearChange
import Test262TlaWorld

/-! The queue and the reverse delivery log are separate components.
Native promises reuse their slot. Every other operand allocates, settles
and subscribes in that order before the single scheduled resumption. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock Turn Queue Job V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

abbrev Timed := Code Clock

def bare : Flow.Linear.Projection Queue Queue :=
  Flow.Linear.projection id (fun _ s => s)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def engine : Flow.Linear.Projection Queue Clock :=
  Flow.Linear.projection Clock.engine (fun s t => {s with engine := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def issue (r : Outcome) : Code Queue Nat :=
  AsyncTaskComposition.slot bare (.settle · r)

def resolve : V → Code Queue Nat
  | .promise id => .done id
  | v => issue (.fulfilled v)

def register (k : Turn) (v : V) : Code Queue Unit :=
  (resolve v).bind fun id => AsyncTaskComposition.operation bare (.on id k)

def suspend (k : Turn) (v : V) : Timed Unit :=
  .read fun c => insist c.engine.queue.isEmpty (engine.lift id (register k v))

def resume (k : Turn) : Timed Outcome :=
  .read fun c => match c.engine.queue with
  | [(actual,r)] =>
    if actual = k then
      .write ⟨{c.engine with queue := []},(actual,r)::c.reverse⟩ (.done r)
    else .blocked "different continuation"
  | _ => .blocked "expected one continuation"

def wait (k : Turn) (v : V) : Timed Outcome :=
  (suspend k v).bind fun _ => resume k

theorem issue_eq (s : Queue) (r : Outcome) :
    effect (issue r) s = ModuleAwait.issued s r := by
  rw [issue,AsyncTaskComposition.slot_eq,AsyncTaskComposition.settled_eq]
  dsimp only [bare,Flow.Linear.projection,id]
  rw [ModuleAwait.issued]
  cases s.alloc.settle s.fresh r <;> rfl

theorem resolve_eq (s : Queue) (v : V) :
    effect (resolve v) s = ModuleAwait.resolve s v := by
  cases v <;> first | rfl | exact issue_eq _ _

theorem register_eq (s : Queue) (k : Turn) (v : V) :
    store (register k v) s =
      (ModuleAwait.resolve s v >>= fun p => p.2.subscribe p.1 k) := by
  rw [register,store_bind,resolve_eq]
  cases ModuleAwait.resolve s v with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [AsyncTaskComposition.subscribed_eq]
    dsimp only [bare,Flow.Linear.projection,id]
    cases p.2.subscribe p.1 k <;> rfl

theorem suspend_eq (c : Clock) (k : Turn) (v : V) :
    store (suspend k v) c = ModuleAwait.suspend c k v := by
  rw [suspend,store_read,store_test,Flow.Linear.lift_store,register_eq,ModuleAwait.suspend]
  cases c.engine.queue.isEmpty with
  | false => rfl
  | true =>
    dsimp only [engine,Flow.Linear.projection]
    cases ModuleAwait.resolve c.engine v with
    | none => rfl
    | some p =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases p.2.subscribe p.1 k <;> rfl

theorem resume_eq (c : Clock) (k : Turn) :
    effect (resume k) c = ModuleAwait.resume c k := by
  rw [resume,effect,ModuleAwait.resume]
  rcases c.engine.queue with _|⟨⟨actual,r⟩,_|⟨_,_⟩⟩
  · rfl
  · by_cases eq : actual = k
    · subst actual; simp [guard,effect]
    · simp [guard,eq,effect]; rfl
  · rfl

theorem wait_eq (c : Clock) (k : Turn) (v : V) :
    effect (wait k v) c = ModuleAwait.wait c k v := by
  rw [wait,Flow.Linear.resume,suspend_eq,ModuleAwait.wait]
  cases ModuleAwait.suspend c k v with
  | none => rfl
  | some stop => exact resume_eq stop k

end JsProof.Test262.TlaComposition
