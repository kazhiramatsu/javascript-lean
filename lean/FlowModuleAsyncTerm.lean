import FlowModuleAsyncWait
import Test262ModuleAsyncEval

/-! Expression sequencing keeps the current store on rejection. Name
resolution and the target write of a getter are separate VM actions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

abbrev Term := Task Outcome

def proceed (x : Term) (next : V → Term) : Term :=
  x.bind fun
    | .fulfilled v => next v
    | .rejected v => .done (.rejected v)

theorem proceed_eq {x : Term} {next : V → Term} {src : V → World → ModuleAsync.Answer}
    (same : ∀ v s, effect (next v) s = src v s) (s : World) :
    effect (proceed x next) s = ModuleAsync.proceed (effect x s) src := by
  rw [proceed,Flow.Linear.sequence,ModuleAsync.proceed]
  rcases effect x s with _|⟨r,t⟩
  · rfl
  · cases r with
    | fulfilled v => exact same v t
    | rejected => rfl

theorem rejected {x : Term} {v : V} {s t : World}
    (left : effect x s = some (.rejected v,t)) (next : V → Term) :
    effect (proceed x next) s = some (.rejected v,t) := by
  rw [proceed,Flow.Linear.sequence,left]; rfl

def promise (made : Task Nat) : Term :=
  made.bind fun id => .done (.fulfilled (.promise id))

theorem promise_eq (made : Task Nat) (s : World) :
    effect (promise made) s = ModuleAsync.asPromise (effect made s) := by
  rw [promise,Flow.Linear.sequence,ModuleAsync.asPromise]
  rcases effect made s with _|⟨id,t⟩ <;> rfl

def applyEdit (x : String) : ModuleAsync.Edit → Command
  | .put v => changeSlot fun s => ModuleAsync.bind s x (.scalar v)
  | .increment n =>
    .read fun s => fetch (ModuleAwait.lookup x s.env) fun v =>
      fetch (ModuleAsync.natural v) fun i => fetch (ModuleAsync.exactNumber (i+n)) fun result =>
        changeSlot fun t => ModuleAsync.bind t x result

theorem edit_eq (x : String) (change : ModuleAsync.Edit) (s : World) :
    store (applyEdit x change) s = ModuleAsync.edit s x change := by
  cases change with
  | put => rw [applyEdit,changeSlot,update_eq]; rfl
  | increment n =>
    rw [applyEdit,store_read,store_fetch,ModuleAsync.edit]
    cases ModuleAwait.lookup x s.env with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [store_fetch]
      cases ModuleAsync.natural v with
      | none => rfl
      | some i =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [store_fetch]
        cases ModuleAsync.exactNumber (i+n) with
        | none => rfl
        | some result => exact update_eq (fun t => ModuleAsync.bind t x result) s

def getter (x key : String) : Term :=
  .read fun s => fetch (ModuleAwait.lookup x s.env) fun v =>
    .read fun t => fetch (ModuleAsync.entity t v) fun
      | .getter k target change => insist (k == key)
        ((applyEdit target change).bind fun _ => .done normal)
      | _ => .blocked "getter expected"

theorem getter_eq (x key : String) (s : World) :
    effect (getter x key) s = ModuleAsync.evaluate s (.read x key) := by
  rw [getter,effect,Flow.Linear.lookup,ModuleAsync.evaluate]
  cases ModuleAwait.lookup x s.env with
  | none => rfl
  | some v =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [effect,Flow.Linear.lookup]
    rcases ModuleAsync.entity s v with _|e
    · rfl
    · cases e <;> try rfl
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.test,Flow.Linear.resume,edit_eq]
      rfl

end JsProof.Test262.ModuleAsyncComposition
