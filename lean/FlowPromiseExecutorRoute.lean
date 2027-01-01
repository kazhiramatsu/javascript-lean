import FlowPromiseExecutorBody
import FlowLinearStore
import Test262PromiseExecutorRoute

/-!
The resolver lookup, iterator acquisition, exhaustion, direct invocation
and dependent registration are separate actions. Constructor failure
skips all of them, even if a later operand would be unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseExecutorComposition
open PromiseExecutor
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Events := Code (List Event) Unit

def emit (event : Event) : Events :=
  .read fun xs => .write (xs ++ [event]) (.done ())

def exhaust (op : AsyncPromiseIter.Op) : Events :=
  (emit .iterator).bind fun _ => (emit .finished).bind fun _ =>
    match op with
    | .all | .allSettled => emit (.invoke false .emptyArray)
    | .any => emit (.invoke true .aggregate)
    | .race => .done ()

def readResolve (op : AsyncPromiseIter.Op) (lookup : Lookup) (actual : Actual) : Events :=
  (emit .getResolve).bind fun _ =>
    match lookup with
    | .missing => emit (.invoke true .typeError)
    | .throwsOnGet => emit (.invoke true .testError)
    | .ordinary | .throwsOnCall =>
      match actual with
      | .array none => exhaust op
      | _ => .blocked "an empty input is required after reading resolve"

def followPlan (method : Method) (actual : Actual) : Events :=
  match method with
  | .direct reject => emit (.invoke reject (.direct actual))
  | .dependent =>
    match actual with
    | .omitted => emit .register
    | _ => .blocked "unexpected argument for then"
  | .group op lookup => readResolve op lookup actual

def routePlan (x : Trial) (r : PromiseExecutor.Completion) : Events :=
  match r.error with
  | none => followPlan x.method x.argument
  | some _ => .done ()

theorem follow_eq (method : Method) (v : Actual) :
    Flow.Linear.store (followPlan method v) [] = follow method v := by
  cases method with
  | direct => rfl
  | dependent => cases v <;> rfl
  | group op lookup =>
    cases lookup with
    | missing | throwsOnGet => rfl
    | ordinary | throwsOnCall =>
      cases v with
      | array item => cases item <;> cases op <;> rfl
      | _ => rfl

theorem route_eq (x : Trial) (r : PromiseExecutor.Completion) :
    Flow.Linear.store (routePlan x r) [] = route x r := by
  rw [routePlan,route]
  cases r.error with
  | none => exact follow_eq ..
  | some => rfl

theorem unvisited_iff (x : Trial) (r : PromiseExecutor.Completion) :
    Flow.VM.Trace expansion (Flow.VM.start (routePlan x r) [])
      (Flow.VM.start (.done ()) []) ↔ r.error.isSome = true := by
  rw [Flow.Linear.store_trace,route_eq,no_effects_iff]

theorem registration {x : Trial} {r : PromiseExecutor.Completion} {events : List Event}
    (trace : Flow.VM.Trace expansion (Flow.VM.start (routePlan x r) [])
      (Flow.VM.start (.done ()) events)) :
    events = [.register] ↔ x.method.subscribes = true ∧ r.error = none := by
  rw [Flow.Linear.store_trace,route_eq] at trace
  exact only_dependency trace

end JsProof.Test262.PromiseExecutorComposition
