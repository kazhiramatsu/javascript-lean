import FlowEvalScopesShadow
import Test262EvalScopesNested

/-!
The outer direct eval allocates its own variable frame in strict
code. The inner eval recovers code from the actual string and can use
the alias of the intrinsic. The outer result r and subsequent harness
lookup occur only after restoring the outer function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalScopesComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str flag)
open Objects.Compound
open EvalScopes (State context evaluator)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : State} {caller direct strict : Bool} {text : Text}
  {v : V} {name : String}
open EvalScopes (Query Route)
variable {kind : Route} {q : Query}
open EvalScopes (Source LabelTest labelled literal assertion testcase)
variable {p : LabelTest}


open EvalScopes (Nested varOwner)

def instantiate (caller : Bool) (unit : Nested) : Code State Unit :=
  (enter 5 true).bind fun _ =>
    (alias caller (varOwner caller) unit.query.alias).bind fun _ =>
      bindCell (varOwner caller) unit.name (literal unit.value)

theorem instantiate_eq (caller : Bool) (unit : Nested) (s : State) :
    store (instantiate caller unit) s = EvalScopes.instantiate s caller unit := by
  rw [instantiate,store_prefix (enter_eq ..),EvalScopes.instantiate]
  exact store_after (alias_eq ..) (fun _ => bind_eq ..)

theorem owns {unit : Nested} (h : Trace (instantiate caller unit) s () t) :
    EvalScopes.findCell (varOwner caller) unit.name t.heap.extra = some (literal unit.value) ∧
    (caller = true → varOwner caller ≠ 1) ∧ (caller = false → varOwner caller = 1) :=
  EvalScopes.instantiate_exact ((instantiate_eq ..).symm.trans (store_trace.mp h))

def assertReady (caller : Bool) := bound caller "assert" assertion

def nested (caller : Bool) (name : String) (text : Text) : Code State Unit :=
  (bound caller "eval" evaluator).bind fun _ => .read fun callee =>
    fetch (EvalScopes.inner text) fun unit => require (unit.name = name) <|
      (instantiate caller unit).bind fun _ =>
        (invoke caller unit.query.route unit.query.text).bind fun v =>
          (restore callee).bind fun _ => (bindCell 1 "r" v).bind fun _ =>
            (assertReady caller).bind fun _ => bound caller "r" (flag true)

theorem nested_eq (caller : Bool) (name : String) (text : Text) (s : State) :
    store (nested caller name text) s = EvalScopes.nested s caller name text := by
  rw [nested,EvalScopes.nested]
  apply store_after (bound_eq ..)
  intro callee
  rw [store_read]
  apply store_lookup
  intro unit
  rw [store_require]
  apply continue_eq
  intro _
  apply store_after (instantiate_eq ..)
  intro entered
  apply store_on (invoke_eq ..)
  intro v t
  rw [store_prefix (restore_eq ..),store_prefix (bind_eq ..)]
  exact store_after (bound_eq ..) (fun _ => bound_eq ..)

theorem nested_iff : Trace (nested caller name text) s () t ↔
    EvalScopes.NestedRun s caller name text t := by
  rw [Trace,store_trace,nested_eq,EvalScopes.nested_iff]

def assertEval (caller : Bool) (source : Source) : Code State Unit :=
  (assertReady caller).bind fun _ =>
    (invoke caller source.route source.text).bind fun v => require (v = flag true) (.done ())

theorem assert_eq (caller : Bool) (source : Source) (s : State) :
    store (assertEval caller source) s = EvalScopes.assertEval s caller source := by
  rw [assertEval,EvalScopes.assertEval]
  apply store_after (bound_eq ..)
  intro u
  apply store_on (invoke_eq ..)
  intro v t
  rw [store_require];rfl

def exercise (caller : Bool) (p : LabelTest) :=
  match p.site with
  | .nested => nested caller p.key p.query.text
  | _ => assertEval caller p.query

theorem exercise_eq (caller : Bool) (p : LabelTest) (s : State) :
    store (exercise caller p) s = EvalScopes.exercise caller p s := by
  rw [exercise,EvalScopes.exercise]
  cases p.site with
  | nested => exact nested_eq ..
  | _ => exact assert_eq ..

def lookupRun (caller : Bool) (p : LabelTest) : Code State Unit :=
  (routine p caller).bind fun _ => (lexical p caller).bind fun _ =>
    (exercise caller p).bind fun _ => (restore (labelled p)).bind fun _ => .read fun closed =>
      require (closed.slot p.key = some (.data (literal p.outside) true true false)) <|
        require (closed.slot "testcase" = some (.data testcase true true false)) (.done ())

theorem lookupRun_eq (caller : Bool) (p : LabelTest) :
    store (lookupRun caller p) (labelled p) = EvalScopes.lookupRun caller p := by
  rw [lookupRun,EvalScopes.lookupRun]
  apply store_after (routine_eq ..)
  intro s
  apply store_after (lexical_eq ..)
  intro u
  apply store_after (exercise_eq ..)
  intro t
  rw [store_prefix (restore_eq ..),store_read,store_require]
  apply continue_eq
  intro _
  rw [store_require];rfl

theorem lookupRun_iff :
    Trace (lookupRun caller p) (labelled p) () t ↔ EvalScopes.LookupChecked caller p t := by
  rw [Trace,store_trace,lookupRun_eq,EvalScopes.lookup_iff]

end JsProof.Test262.EvalScopesComposition
