import FlowModuleAsyncReplace
import FlowLinearUntilCut

/-! A queue turn runs exactly one reaction, stopping only on a wakeup
or an empty queue. Delivery of the module's own outcome is recorded
separately and does not stop the queue. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

def keepGoing (op : Command) : Task (Option Outcome) := op.bind fun _ => .done none

theorem keepGoing_eq (op : Command) (s : World) :
    effect (keepGoing op) s = (do return (none,← store op s)) := by
  rw [keepGoing,Flow.Linear.resume]; rfl

def dispatch : Job → Task (Option Outcome)
  | (.callThen id method,.fulfilled _) => keepGoing (invoke id method)
  | (.callThen ..,.rejected _) => .blocked "invalid invocation"
  | (.multiply id factor,r) => keepGoing (multiply id factor r)
  | (.push id d,r) => keepGoing (push id d r)
  | (.compare id xs,r) => keepGoing (compare id xs r)
  | (.notify id,r) => keepGoing (notify id r)
  | (.replace id x edits,r) => keepGoing (job id x edits r)
  | (.wake _,r) => .done (some r)
  | (.moduleDone,r) => .read fun s => .write {s with delivered := r :: s.delivered} (.done none)

theorem dispatch_eq (j : Job) (s : World) :
    effect (dispatch j) s = ModuleAsync.react s j := by
  rcases j with ⟨op,r⟩
  cases op with
  | callThen =>
    cases r with
    | fulfilled => rw [dispatch,keepGoing_eq,invoke_eq,ModuleAsync.react]
    | rejected => rfl
  | multiply => rw [dispatch,keepGoing_eq,multiply_eq,ModuleAsync.react]
  | push => rw [dispatch,keepGoing_eq,push_eq,ModuleAsync.react]
  | compare => rw [dispatch,keepGoing_eq,compare_eq,ModuleAsync.react]
  | notify => rw [dispatch,keepGoing_eq,notify_eq,ModuleAsync.react]
  | replace => rw [dispatch,keepGoing_eq,job_eq,ModuleAsync.react]
  | wake | moduleDone => rfl

def turn : Task (Option (Option Outcome)) :=
  .read fun s => match s.engine.queue with
    | [] => .done (some none)
    | j :: rest =>
      .write (ModuleAsync.popped s j rest) ((dispatch j).bind fun
        | none => .done none
        | some v => .done (some (some v)))

theorem turn_eq (s : World) :
    effect turn s =
      match s.engine.queue with
      | [] => some (some none,s)
      | j :: rest => do
        let (r,t) ← ModuleAsync.react (ModuleAsync.popped s j rest) j
        return (r.map some,t) := by
  rw [turn,effect]
  cases s.engine.queue with
  | nil => rfl
  | cons j rest =>
    rw [effect,Flow.Linear.sequence,dispatch_eq]
    dsimp only
    rcases ModuleAsync.react (ModuleAsync.popped s j rest) j with _|⟨_|v,t⟩ <;> rfl

def pump := Flow.Linear.Until.loop turn

theorem pump_eq (n : Nat) (s : World) : effect (pump n) s = ModuleAsync.pump n s := by
  unfold pump
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Flow.Linear.Until.loop,Flow.Linear.sequence,turn_eq,ModuleAsync.pump]
    cases s.engine.queue with
    | nil => rfl
    | cons j rest =>
      dsimp only
      rcases ModuleAsync.react (ModuleAsync.popped s j rest) j with _|⟨_|v,t⟩
      · rfl
      · exact ih t
      · rfl

end JsProof.Test262.ModuleAsyncComposition
