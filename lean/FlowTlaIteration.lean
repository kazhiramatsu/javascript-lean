import FlowTlaControl
import FlowTlaClose

/-! The initial lexical head is uninitialized while evaluating the
iterable. A fulfilled item allows entry to the body, whose local scope
is released before IteratorClose. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock World Program Decl Expr Operand Iteration LoopHead V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

def element (head : LoopHead) (source : ModuleAwait.Expr) : Action :=
  match head with
  | .lexical x => .read fun w =>
      .write (w.enter x none) (leave (some x) (evaluate source))
  | _ => evaluate source

def iteration (head : LoopHead) (source : ModuleAwait.Expr)
    (kind : Iteration) (body : Action) : Action :=
  proceed (element head source) fun item => .read fun w =>
    .write (w.ref (.fresh .array)).2 <|
      proceed (first item kind) fun value =>
        (change fun s => ModuleAwait.inner s head value).bind fun _ =>
          (leave (ModuleAwait.temporary head) body).bind fun r => close r kind

theorem evaluated (e : ModuleAwait.Expr) : Models (evaluate e) (fun s => ModuleAwait.evaluate s e) :=
  fun s => evaluate_eq s e

theorem element_eq (w : World) (head : LoopHead) (e : ModuleAwait.Expr) :
    effect (element head e) w = ModuleAwait.element w head e := by
  cases head with
  | lexical name => exact (evaluated e).leave (some name) (w.enter name none)
  | ref | «variable» => exact evaluate_eq _ _

private theorem exit_loop {body : Action} {f : Meaning} (hb : Models body f)
    (name : Option String) (kind : Iteration) (s : World) :
    effect ((leave name body).bind fun r => close r kind) s =
      (do let (r,t) ← ModuleAwait.scopeExit name (f s)
          ModuleAwait.close t r kind) := by
  rw [sequence,hb.leave name]
  dsimp only
  cases ModuleAwait.scopeExit name (f s) with
  | none => rfl
  | some p => exact close_eq _ _ _

theorem Models.iteration {body : Action} {f : Meaning} (hb : Models body f)
    (head : LoopHead) (src : ModuleAwait.Expr) (kind : Iteration) :
    Models (iteration head src kind body) (fun s => ModuleAwait.iterate f s kind head src) := by
  intro s
  dsimp only
  rw [TlaComposition.iteration,TlaComposition.proceed,sequence,element_eq,ModuleAwait.iterate]
  rcases ModuleAwait.element s head src with _|⟨⟨v⟩|⟨_⟩,t⟩
  · rfl
  · dsimp only [Option.bind_eq_bind,Option.bind]
    rw [effect,effect,TlaComposition.proceed,sequence,first_eq]
    generalize t.ref (.fresh .array) = pair
    obtain ⟨_,u⟩ := pair
    dsimp only
    rcases ModuleAwait.first u v kind with _|⟨⟨a⟩|⟨_⟩,z⟩
    · rfl
    · dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.resume,change,Flow.Linear.update_eq]
      cases ModuleAwait.inner z head a with
      | none => rfl
      | some w => exact exit_loop hb _ _ w
    · rfl
  · rfl

end JsProof.Test262.TlaComposition
