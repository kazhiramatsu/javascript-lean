import FlowTryScopeBind
import FlowTryFlowRun
import Test262TryScopeRun

/-!
Script instantiation reserves each destination before the globals are
initialized. The catch block's lexical frame is distinct from the
frame retained by any default initializer. TryFlow carries the actual
store across the throw, the catch and subsequent outside statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Region Chain globals parameters variables)
open ParameterScopeComposition (put put_eq assign assign_eq save save_eq)
open Values (Datum Text)
open TryScope (Effect)
variable {s t : Store} {env : Chain} {a : Effect} {as bs : List Effect}
open TryScope (Pattern Payload asArray)
variable {pat : Pattern} {payload : Payload} {src : Text}
variable {p : TryScope.Program}

def reserve (name : String) : Code Store Unit := put .global name (some (.value .undef))

theorem hoist_eq (names : List String) (s : Store) :
    store (Flow.Series.compile reserve names) s = some (TryScope.hoist names s) := by
  induction names generalizing s with
  | nil => rfl
  | cons name names ih =>
    rw [Flow.Series.compile,TryScope.hoist,reserve,store_prefix (put_eq ..)]
    exact ih _

def initial (p : TryScope.Program) : Code Store Unit :=
  (Flow.Series.compile reserve p.destinations).bind fun _ =>
    put .global "x" (if p.globalLex then none else some (.value .undef))

theorem initial_eq (p : TryScope.Program) : store (initial p) {} = some p.initial := by
  rw [initial,store_prefix (hoist_eq ..)]; rfl

def openBlock (p : TryScope.Program) : Code Store Unit :=
  if p.blockLex then put .variable "x" none else .done ()

theorem openBlock_eq (p : TryScope.Program) (s : Store) :
    store (openBlock p) s = some (p.openBlock s) := by
  rw [openBlock,TryScope.Program.openBlock]; cases p.blockLex <;> rfl

def attempt (p : TryScope.Program) : TryFlowComposition.Block Store Payload :=
  (effects globals p.attempt).bind fun _ => .done (.thrown p.thrown)

theorem attempt_eq (p : TryScope.Program) : TryFlowComposition.Implements (attempt p) p.begin := by
  intro s
  rw [attempt,resume,effects_eq,TryScope.Program.begin]; rfl

def handler (p : TryScope.Program) : TryFlowComposition.Catch Store Payload :=
  fun x =>
    (enter p.pattern x).bind fun _ =>
    (openBlock p).bind fun _ =>
    (effects variables p.block).bind fun _ => .done (.normal none)

theorem handles (p : TryScope.Program) :
    TryFlowComposition.Handles (some (handler p)) (some p.handler) := by
  intro x s
  rw [handler,resume,enter_eq,TryScope.Program.handler]
  apply continue_eq; intro u
  rw [resume,openBlock_eq,Option.bind_eq_bind,Option.bind_some,resume,effects_eq]; rfl

def protectedBody (p : TryScope.Program) :=
  TryFlowComposition.protect .undef (attempt p) (some (handler p)) none

theorem protected_iff {r} :
    Trace (protectedBody p) s r t ↔ TryFlow.Execution .undef p.begin (some p.handler) none s (r,t) :=
  TryFlowComposition.protect_iff (attempt_eq p) (handles p) trivial

def run (p : TryScope.Program) : Code Store Unit :=
  (initial p).bind fun _ =>
  (effects globals p.before).bind fun _ =>
  (protectedBody p).bind fun _ => effects globals p.outside

theorem run_eq (p : TryScope.Program) : store (run p) {} = p.run := by
  rw [run,store_prefix (initial_eq p),TryScope.Program.run]
  apply store_after (effects_eq ..)
  intro s
  rw [store_bind,protectedBody,
    TryFlowComposition.protect_eq (attempt_eq p) (handles p) (show
      TryFlowComposition.Cleans (V := Payload) (S := Store) none none from trivial)]
  apply continue_eq
  rintro ⟨r,t⟩
  exact effects_eq ..

theorem run_iff : Trace (run p) {} () t ↔ p.Executed t := by
  rw [Trace,store_trace,run_eq,TryScope.run_iff]

end JsProof.Test262.TryScopeComposition
