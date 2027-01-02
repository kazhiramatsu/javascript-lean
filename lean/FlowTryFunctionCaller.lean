import FlowTryFunctionBody
import Test262TryFunctionCheck

/-!
The caller installs a returned value only on the normal edge.
A propagated throw skips both assignment and the following body.
The post-call comparison runs with the caller's original scope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryFunctionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryLoop (Store Scope)
open TryLoopComposition (Statement Atom Represents simple simple_eq follow follow_eq build builds
  handler handles finalizer cleans put)
open TryFunction (Instruction Body Caller Answer Row)
variable {s t : Store} {r : Row} {b : Body} {answer : Answer} {rs us : List Row}

def assignment (id : Nat) : Answer → Statement
  | .ok v => fun _ => (put (.x id) v).bind fun _ => .done (.normal none)
  | .error x => fun _ => .done (.thrown x)

theorem assignment_eq (id a) : Represents (assignment id a) (TryFunction.assignment id a) := by
  intro scope s
  cases a <;> rfl

def attempt (id : Nat) (a : Answer) (c : Caller) : Statement :=
  follow (assignment id a) (build c.inside)

theorem attempt_eq (id a c) : Represents (attempt id a c) (Caller.attempt id a c) :=
  fun scope s => follow_eq (assignment_eq id a) (builds _) scope s

theorem skipped (id : Nat) (x : Atom) (c : Caller) (scope s) :
    Trace (attempt id (.error x) c scope) s (.thrown x) s := by
  rw [Trace,trace_iff,attempt_eq _ _ _ scope s]
  exact TryFunction.thrown_skips ..

def resumeCaller (id : Nat) (a : Answer) (c : Caller) : Statement :=
  match c.parameter with
  | none => attempt id a c
  | some name => fun scope => TryFlowComposition.protect .undef (attempt id a c scope)
      (handler (.clause (some name)) (build c.handler) scope) none

theorem resume_eq (id a c) : Represents (resumeCaller id a c) (Caller.continueWith id a c) := by
  unfold resumeCaller Caller.continueWith
  cases c.parameter with
  | none => exact attempt_eq id a c
  | some name =>
    intro scope s
    refine TryFlowComposition.protect_eq (attempt_eq id a c scope)
      (handles (builds _) _ _) ?_ _ _
    exact trivial

def observe (id : Nat) (a : Answer) (c : Caller) : Statement :=
  follow (resumeCaller id a c) (build c.after)

theorem observe_eq (id a c) : Represents (observe id a c) (Caller.observe id a c) :=
  fun scope s => follow_eq (resume_eq id a c) (builds _) scope s

def prepare (r : Row) : Code Store Unit :=
  (put (.x r.id) .undef).bind fun _ =>
  (if r.hasCounter then put (.c r.id) (.integer 0) else .done ()).bind fun _ =>
    if r.caller.parameter.isSome then
      .read fun s => .write (TryFunction.enter s) (.done ())
    else .done ()

theorem prepare_eq (r s) : store (prepare r) s = some (Row.pre r s) := by
  rw [prepare,Row.pre]
  cases r.hasCounter <;> cases r.caller.parameter.isSome <;> rfl

def normal : TryFlow.Result Atom → Code Store Unit
  | .normal (some .undef) => .done ()
  | _ => .blocked "expected a normal undefined result"

def row (r : Row) : Code Store Unit :=
  (prepare r).bind fun _ =>
    (invoke r.body).bind fun a => insist (r.caller.matchesResult a)
      ((observe r.id a r.caller []).bind normal)

theorem row_eq (r s) : store (row r) s = Row.run r s := by
  rw [row,store_then,prepare_eq,Row.run]
  dsimp only [Option.bind,Bind.bind]
  rw [store_bind,invoke_eq]
  apply continue_eq
  rintro ⟨a,t⟩
  rw [store_test]
  apply continue_eq
  intro _
  rw [store_bind,observe_eq _ _ _ [] t]
  apply continue_eq
  rintro ⟨out,u⟩
  cases out with
  | normal slot =>
    cases slot with
    | none => rfl
    | some x => cases x <;> rfl
  | _ => rfl

theorem row_iff : Trace (row r) s () t ↔ r.Proved s t := by
  rw [Trace,store_trace,row_eq,TryFunction.row_iff]

end JsProof.Test262.TryFunctionComposition
