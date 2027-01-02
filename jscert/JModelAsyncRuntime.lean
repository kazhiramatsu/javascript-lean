import JModelAsyncMachine
import Test262Async

/-!
A runtime step returns an ordinary value, a thrown value, or no
supported transition. A failed comparison records the assertion before
raising a fresh error. Neither operand is evaluated twice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncScript
open Test262 Flow.Linear
abbrev Store := Async.Runtime
abbrev Op := Code Store

def evaluate (arg : Async.Value) (x : Async.Expr) : Op Async.Value :=
  Flow.Plan.action (fun s => s.eval arg x) "unbound script name"

theorem eval_eq (arg : Async.Value) (x : Async.Expr) (s : Store) :
    effect (evaluate arg x) s = s.eval arg x :=
  Flow.Linear.action _ _ _

def changeStore (f : Store → Store) : Op Unit :=
  .read fun s => .write (f s) (.done ())

def update (f : Store → Option Store) : Op Unit := AsyncMachine.modify f

theorem update_eq (f : Store → Option Store) (s : Store) :
    effect (update f) s = (f s).map (Prod.mk ()) := by
  rw [update,AsyncMachine.modify,effect,Flow.Linear.lookup]
  cases f s <;> rfl

def test (expected : Bool) (a b : Async.Value) : Op (Option Async.Value) :=
  .read fun s =>
    if expected == a.same b then .write (s.push (.check true)) (.done none)
    else
      let t := s.push (.check false)
      .write {t with nextObject := t.nextObject + 1,checks := false}
        (.done (some (.testError t.nextObject)))

def perform (arg : Async.Value) : Async.Effect → Op (Option Async.Value)
  | .report x => (evaluate arg x).bind fun v =>
      .read fun s => .write (s.report v) (.done none)
  | .assign name x => (evaluate arg x).bind fun v =>
      (update fun s => s.store name v).bind fun _ => .done none
  | .check expected lhs rhs =>
      (evaluate arg lhs).bind fun a => (evaluate arg rhs).bind fun b => test expected a b

theorem perform_eq (arg : Async.Value) (op : Async.Effect) (s : Store) :
    effect (perform arg op) s = s.effect arg op := by
  cases op with
  | report x =>
    rw [perform,sequence,eval_eq,Async.Runtime.effect]
    rcases s.eval arg x with _ | ⟨_,_⟩ <;> rfl
  | assign name x =>
    rw [perform,sequence,eval_eq,Async.Runtime.effect]
    rcases s.eval arg x with _ | ⟨v,t⟩
    · rfl
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,update_eq]
    cases t.store name v <;> rfl
  | check expected lhs rhs =>
    rw [perform,sequence,eval_eq,Async.Runtime.effect]
    rcases s.eval arg lhs with _ | ⟨a,t⟩
    · rfl
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,eval_eq]
    rcases t.eval arg rhs with _ | ⟨b,u⟩
    · rfl
    dsimp only [Bind.bind,Option.bind]
    rw [test,effect]
    cases expected == a.same b <;> rfl

theorem failed_check {arg a b : Async.Value} {lhs rhs : Async.Expr} {s t u : Store}
    {expected : Bool} (left : s.eval arg lhs = some (a,t))
    (right : t.eval arg rhs = some (b,u)) (fails : (expected == a.same b) = false) :
    AsyncMachine.Ends (perform arg (.check expected lhs rhs)) s (some (.testError u.nextObject))
      {u.push (.check false) with nextObject := u.nextObject + 1,checks := false} := by
  apply trace_iff.mpr
  rw [perform_eq,Async.Runtime.effect,left,Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [right,Option.bind_some]
  dsimp only
  rw [fails]
  rfl

end JsProof.JSCert.Registered.AsyncScript
