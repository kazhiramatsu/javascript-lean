import FlowTryFlowRun
import FlowLinearIsolate
import FlowLinearQuery
import Test262TryInteger

/-!
A missing identifier prevents writing the numeric field. A failed
assertion in the body is catchable, so preserve the failure counter
even when the handler returns normally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryIntegerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryFlowComposition (Block Implements Handles)
open Values (Number Text)
open TryInteger (Effects Fault Guard Call)
abbrev World := TryInteger.State
variable {s t : World} {x : Number} {bad expected : Bool} {w : TryInteger.Write}
  {u : Effects} {r : TryFlow.Result Fault} {c : Call} {cs ds : List Call}

def precheck (x : Number) : Query.Op TryInteger.Guard :=
  fetch (TryInteger.floor x) fun n =>
    if n.strictEqual x then .done ⟨n,true,x.isNaN⟩
    else .done ⟨n,false,true⟩

theorem precheck_eq (x : Number) : Query.eval (precheck x) = TryInteger.query x := by
  rw [precheck,Query.lookup,TryInteger.query]
  apply continue_eq
  intro y
  cases y.strictEqual x <;> rfl

def assertion (fails : Bool) : Block Effects Fault :=
  if fails then .read fun s =>
    .write {s with failed := s.failed+1} (.done (.thrown .testFailure))
  else .done (.normal (some .undef))

def body (x : Number) (bad expected : Bool) : Block Effects Fault :=
  if bad then .done (.thrown .missing)
  else .read fun s =>
    .write {s with writes := .number x :: s.writes} (assertion expected)

def handler (expected : Bool) (error : Fault) : Block Effects Fault :=
  let field := match error with
    | .missing => some TryInteger.Write.referenceText
    | .testFailure => some .testText
    | .undef => none
  fetch field fun value => .read fun s =>
    .write {s with caught := some error,writes := value::s.writes} (assertion (!expected))

theorem body_eq (x : Number) (bad expected : Bool) :
    Implements (body x bad expected) (TryInteger.body x bad expected) := by
  intro u; cases bad <;> cases expected <;> rfl

theorem handler_eq (expected : Bool) :
    Handles (some (handler expected)) (some (TryInteger.handle expected)) := by
  intro e u; cases e <;> cases expected <;> rfl

def guarded (x : Number) (bad expected : Bool) :=
  TryFlowComposition.protect .undef (body x bad expected) (some (handler expected)) none

theorem guarded_eq (x : Number) (bad expected : Bool) :
    effect (guarded x bad expected) {} = TryInteger.executes x bad expected :=
  TryFlowComposition.protect_eq (body_eq x bad expected) (handler_eq expected)
    (f := none) (d := none) trivial .undef {}

theorem guarded_iff :
    Trace (guarded x bad expected) {} r u ↔ TryInteger.Execution x bad expected (r,u) := by
  rw [Trace,trace_iff,guarded_eq,TryInteger.executes,TryFlow.run_iff]
  rfl

theorem caught_failure (x : Number) :
    Trace (guarded x false true) {} (.normal (some .undef))
      ⟨[.testText,.number x],some .testFailure,1⟩ :=
  guarded_iff.mpr (TryInteger.silent_failure x)

end JsProof.Test262.TryIntegerComposition
