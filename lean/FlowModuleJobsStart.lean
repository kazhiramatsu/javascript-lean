import FlowModuleJobsLoop

/-! The two schedules start with the same pinned task model. One
registers a callback chain and an array observer. The other assigns
the child promise of a callback to a mutable module binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleJobsComposition
open ModuleAsync (World V Outcome normal)
open ModuleAsyncComposition (Task Command started attach suspend)
open Flow.Linear (effect store expansion machine)
open Flow (Runs)

open Values (Datum Text)

def callbacks : List Text → Nat → ModuleAsyncComposition.Task Nat
  | [],id => .done id
  | x :: xs,id => (attach id (fun child => .push child (.text x))).bind (callbacks xs)

theorem callbacks_eq (xs : List Text) (id : Nat) (s : World) :
    effect (callbacks xs id) s = ModuleJobs.callbacks xs id s := by
  induction xs generalizing id s with
  | nil => rfl
  | cons x xs ih =>
    rw [callbacks,Flow.Linear.sequence,ModuleAsyncComposition.attach_eq,ModuleJobs.callbacks]
    rcases ModuleAsync.attach s id (fun child => .push child (.text x)) with _|⟨next,t⟩
    · rfl
    · exact ih next t

def launch (p : ModuleJobs.Race) : Command :=
  (started (.fulfilled (.scalar p.initial))).bind fun head =>
    (callbacks p.ticks head).bind fun parent =>
      (attach parent (fun id => .compare id (p.expected.map Datum.text))).bind fun observer =>
        (attach observer .notify).bind fun _ => .done ()

theorem launch_eq (p : ModuleJobs.Race) :
    store (launch p) (ModuleAsync.initial {}) = ModuleJobs.launch p := by
  rw [launch,Flow.Linear.store_bind,ModuleAsyncComposition.started_eq,ModuleJobs.launch]
  rcases ModuleAsync.started (ModuleAsync.initial {}) (.fulfilled (.scalar p.initial))
    with _|⟨head,s⟩
  · rfl
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.store_bind,callbacks_eq]
  rcases ModuleJobs.callbacks p.ticks head s with _|⟨parent,t⟩
  · rfl
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.store_bind,ModuleAsyncComposition.attach_eq]
  rcases ModuleAsync.attach t parent (fun id => .compare id (p.expected.map Datum.text))
    with _|⟨observer,u⟩
  · rfl
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.store_bind,ModuleAsyncComposition.attach_eq]
  rcases ModuleAsync.attach u observer .notify with _|⟨_,v⟩ <;> rfl

def seed (p : ModuleJobs.Replacement) : Command := ModuleAsyncComposition.replace p.slot p.steps

def initial (p : ModuleJobs.Replacement) := ModuleAsync.initial {vars := [p.slot]}

theorem seed_eq (p : ModuleJobs.Replacement) : store (seed p) (initial p) = ModuleJobs.seed p :=
  ModuleAsyncComposition.replace_eq ..

def observe : List ModuleJobs.Observation → Command
  | [] => .read fun s => .write (ModuleAsync.report s false) (.done ())
  | x :: xs => .read fun s =>
    Flow.Linear.insist (ModuleJobs.matchesLog s.log x)
      (.write (ModuleAsync.checked s true) (observe xs))

theorem observe_eq (os : List ModuleJobs.Observation) (s : World) :
    store (observe os) s = ModuleJobs.observe os s := by
  induction os generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [observe,Flow.Linear.store_read,Flow.Linear.store_test,Flow.Linear.store_write,ih,
      ModuleJobs.observe]

end JsProof.Test262.ModuleJobsComposition
