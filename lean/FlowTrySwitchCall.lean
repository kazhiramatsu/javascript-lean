import FlowTryCaseBlockRun
import FlowTryFunctionCaller
import Test262TrySwitchGuard

/-!
A protected switch is followed by a return of its result cell.
A selected catch may inspect the thrown value. The finalizer executes
its own return, replacing any earlier pending completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TrySwitchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryLoop (Store Stmt Scope)
open TryLoopComposition (Statement Atom Represents follow follow_eq build builds put)
open TrySwitch (Clause result rescue)
variable {s t : Store} {n : Int} {f : TrySwitch.Function} {out : Except Atom Atom}

def dispatch (v : Int) (cs : List Clause) : Statement :=
  fun scope => CaseBlockComposition.run .undef
    (fun n => .done (.ok (decide (v = n)))) (fun b => build b scope) cs

theorem dispatch_eq (v : Int) (cs : List Clause) :
    Represents (dispatch v cs) (TrySwitch.dispatch v cs) :=
  fun scope => CaseBlockComposition.run_eq (fun _ _ => rfl)
    (fun b => builds b scope) _ _

def give : Statement := fun _ => .read fun s =>
  fetch (s.get result) fun value => .done (.returned value)

theorem give_eq : Represents give TrySwitch.give := by
  intro scope s
  rw [give,effect,Flow.Linear.lookup,TrySwitch.give]; rfl

def body (f : TrySwitch.Function) (v : Int) : Statement :=
  let block := follow (dispatch v f.clauses) give
  match f.protectedBy with
  | none => block
  | some guards => TryLoopComposition.protect block (.clause (some .e))
      (build (rescue v guards)) true give

theorem body_eq (f : TrySwitch.Function) (v : Int) :
    Represents (body f v) (f.body v) := by
  have block : Represents (follow (dispatch v f.clauses) give)
      (TryLoop.sequence (TrySwitch.dispatch v f.clauses) TrySwitch.give) :=
    fun scope s => follow_eq (dispatch_eq v f.clauses) give_eq scope s
  rw [body,TrySwitch.Function.body]
  cases f.protectedBy with
  | none => exact block
  | some guards =>
    exact fun scope s => TryLoopComposition.protect_eq block (builds _) give_eq _ _ scope s

def invoke (f : TrySwitch.Function) (n : Int) : Code Store (Except Atom Atom) :=
  (put result (.integer f.init)).bind fun _ =>
    TryFlowComposition.call .undef .undef (body f n []) none none

theorem invoke_eq (f : TrySwitch.Function) (n : Int) (s : Store) :
    effect (invoke f n) s = f.invoke n s := by
  rw [invoke,resume]
  have start : store (put result (.integer f.init)) s = some (f.start s) := rfl
  rw [start,Option.bind_eq_bind,Option.bind_some]
  exact TryFlowComposition.call_eq (body_eq f n [])
    (show TryFlowComposition.Handles (S := Store) (V := Atom) none none from trivial)
    (show TryFlowComposition.Cleans (S := Store) (V := Atom) none none from trivial) _ _ _

theorem invoke_iff : Trace (invoke f n) s out t ↔ TrySwitch.Called f n s out t := by
  rw [Trace,trace_iff,invoke_eq,TrySwitch.invoke_iff]

theorem monotone (ran : Trace (invoke f n) s out t) : s.failed ≤ t.failed :=
  (invoke_iff.mp ran).safe

end JsProof.Test262.TrySwitchComposition
