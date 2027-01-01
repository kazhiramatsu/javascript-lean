import FlowModuleAsyncExpr

/-! Expression failures can be caught. Popping the lexical handler
does not roll back the heap, recorded assertions, promise slots or jobs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

def assign (x : String) (arg : ModuleAsync.Expr) : Term :=
  .read fun s => insist (ModuleAwait.lookup x s.env).isSome
    (proceed (evaluate arg) fun v =>
      (changeSlot (fun t => ModuleAsync.bind t x v)).bind fun _ => .done normal)

theorem assign_eq (x : String) (arg : ModuleAsync.Expr) (s : World) :
    effect (assign x arg) s = ModuleAsync.assign s x arg := by
  rw [assign,effect,Flow.Linear.test,ModuleAsync.assign,← evaluate_eq]
  cases (ModuleAwait.lookup x s.env).isSome with
  | false => rfl
  | true =>
    dsimp only [guard,Option.bind_eq_bind,Option.bind]
    apply proceed_eq
    intro v t
    rw [Flow.Linear.resume,changeSlot,update_eq]
    rfl

def observe (equal : Bool) (a b : ModuleAsync.Expr) : Term :=
  proceed (evaluate a) fun x => proceed (evaluate b) fun y =>
    .read fun s => if x.same y == equal then .write (ModuleAsync.checked s true) (.done normal)
    else
      .write (ModuleAsync.checked s false) (.read fun u =>
        let (err,w) := ModuleAsync.fresh u .error
        .write w (.done (.rejected err)))

theorem observe_eq (equal : Bool) (a b : ModuleAsync.Expr) (s : World) :
    effect (observe equal a b) s = ModuleAsync.observe s equal a b := by
  rw [observe,ModuleAsync.observe,← evaluate_eq]
  apply proceed_eq
  intro x t
  rw [← evaluate_eq]
  apply proceed_eq
  intro y u
  rw [effect]
  cases (x.same y == equal) <;> rfl

def leave (x : String) (handler : Term) : Term :=
  handler.bind fun r => .read fun t =>
    match t.env with
    | [] => .blocked "missing catch binding"
    | cell :: env => insist (cell.name == x) (.write {t with env} (.done r))

theorem leave_eq (x : String) (handler : Term) (s : World) :
    effect (leave x handler) s = ModuleAsync.leave x (effect handler s) := by
  rw [leave,Flow.Linear.sequence,ModuleAsync.leave]
  rcases effect handler s with _|⟨r,t⟩
  · rfl
  · dsimp only [Option.bind_eq_bind,Option.bind]
    rw [effect]
    cases t.env with
    | nil => rfl
    | cons cell env =>
      dsimp only
      rw [Flow.Linear.test]; rfl

def recover (body : Term) (x : String) (handler : Term) : Term :=
  body.bind fun
  | .fulfilled v => .done (.fulfilled v)
  | .rejected reason => .read fun s =>
    let frame : ModuleAwait.Cell := ⟨x,.mutable,some reason⟩
    .write {s with env := frame :: s.env} (leave x handler)

theorem recover_eq (body : Term) (x : String) (handler : Term)
    {run : World → ModuleAsync.Answer} (ok : ∀ t, effect handler t = run t) (s : World) :
    effect (recover body x handler) s = ModuleAsync.recover (effect body s) x run := by
  rw [recover,Flow.Linear.sequence,ModuleAsync.recover]
  rcases effect body s with _|⟨r,t⟩
  · rfl
  · cases r with
    | fulfilled => rfl
    | rejected =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [effect,effect,leave_eq,ok]

end JsProof.Test262.ModuleAsyncComposition
