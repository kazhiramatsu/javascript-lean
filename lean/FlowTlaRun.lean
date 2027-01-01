import FlowTlaDeclare
import FlowTlaIteration

/-! Compile statements by structural recursion. A terminal break loop
executes initialization, test and at most one body. The syntactic update
belongs to static checks and is unreachable at run time. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock World Program Decl Expr Operand Iteration LoopHead V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

def observe (equal : Bool) (a b : ModuleAwait.Expr) : Action :=
  proceed (evaluate a) fun v => proceed (evaluate b) fun u =>
    if v.same u == equal then .done normal else .read fun w =>
      .write {w with next := w.next + 1} (.done (.rejected (.testError w.next)))

def branch (cond : ModuleAwait.Expr) (yes no : Action) : Action :=
  proceed (evaluate cond) fun v => if v.truth then yes else no

def loop (init : Action) (binding : Option String) (cond : ModuleAwait.Expr)
    (body : Action) : Action :=
  .read fun w =>
    let entry := match binding with
      | some x => w.enter x (some ModuleAwait.undef)
      | none => w
    .write entry <| leave binding (proceed init fun _ => branch cond body (.done normal))

theorem observation (equal : Bool) (a b : ModuleAwait.Expr) :
    Models (observe equal a b) (fun s => ModuleAwait.observe s equal a b) := by
  apply (evaluated a).proceed
  intro v
  apply (evaluated b).proceed
  intro u w
  cases v.same u == equal <;> rfl

theorem Models.branch {yes no : Action} {f g : Meaning}
    (left : Models yes f) (right : Models no g) (e : ModuleAwait.Expr) :
    Models (branch e yes no) (fun s => ModuleAwait.branch s e f g) := by
  apply (evaluated e).proceed
  intro v w
  cases v.truth
  · exact right w
  · exact left w

theorem Models.loop {init body : Action} {f g : Meaning}
    (head : Models init f) (tail : Models body g)
    (name : Option String) (cond : ModuleAwait.Expr) :
    Models (loop init name cond body) (fun s => ModuleAwait.loop s f name cond g) := by
  have halt : Models (.done normal) (fun t => some (normal,t)) := fun _ => rfl
  have next := tail.branch halt cond
  intro w
  cases name with
  | none => exact (head.proceed (fun _ => next)).leave none w
  | some x => exact (head.proceed (fun _ => next)).leave (some x) (w.enter x (some ModuleAwait.undef))

def run : ModuleAwait.Code → Action
  | .empty | .publish .. => .done normal
  | .declare k x value => initializeSlot k x value
  | .derive x f e => derive x f e
  | .eval op e => proceed (evaluate e) fun v =>
      .read fun w => .done (.fulfilled (ModuleAwait.unary w v op))
  | .raise e => proceed (evaluate e) fun v => .done (.rejected v)
  | .observe b e q => observe b e q
  | .seq x y => proceed (run x) fun _ => run y
  | .branch e x y => branch e (run x) (run y)
  | .attempt b n h f => protect (run b) n (run h) (run f)
  | .loop x n e _ y => loop (run x) n e (run y)
  | .each k head e b => iteration head e k (run b)

theorem run_eq (p : ModuleAwait.Code) : Models (run p) (ModuleAwait.run p) := by
  induction p with
  | empty | publish => exact fun _ => rfl
  | declare k x v => exact initialize_eq k x v
  | derive x f e => exact derive_eq x f e
  | eval _ e | raise e => exact (evaluated e).proceed (fun _ _ => rfl)
  | observe => exact observation _ _ _
  | seq _ _ left right => exact left.proceed (fun _ => right)
  | branch _ _ _ left right => exact left.branch right _
  | attempt _ _ _ _ b h f => exact b.protect _ h f
  | loop _ _ _ _ _ head tail => exact head.loop tail _ _
  | each _ _ _ _ b => exact b.iteration _ _ _

theorem no_update (x y : ModuleAwait.Code) (n : Option String) (e : ModuleAwait.Expr)
    (a b : Option ModuleAwait.Expr) :
    run (.loop x n e a y) = run (.loop x n e b y) := by rw [run,run]

end JsProof.Test262.TlaComposition
