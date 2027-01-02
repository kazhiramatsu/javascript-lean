import JSourcePushEffectBorrow

/-! Before and after the call, the receiver is the same object. The length is replaced and the first index stays absent. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


open JsProof.Test262
set_option exponentiation.threshold 4096

def Push.beforeBorrow (negative : Bool) :=
  (EditScripts.execute EditScripts.initial ((Push.borrowedProgram negative).take 2)).getD
    EditScripts.initial

def Push.afterBorrow (negative : Bool) :=
  (EditScripts.execute EditScripts.initial (Push.borrowedProgram negative)).getD EditScripts.initial

def Push.borrowCall : EditScripts.Call := ⟨.ends .push, .basic (.basic (.name "obj")), none, []⟩

def Push.prior (negative : Bool) : Datum :=
  if negative then .number (.ofInt (-1)) else .undef

def Push.checkLength : EditScripts.Expr :=
  .input (.basic (.read (.name "obj") (.key Objects.Assign.lengthKey)))

theorem Push.borrowed_call (negative : Bool) {result : Objects.Outcome EditScripts.State Objects.Value} :
    EditScripts.Invoked (Push.beforeBorrow negative) Push.borrowCall result ↔
      result = (.normal (.primitive (.number .posZero)),Push.afterBorrow negative) := by
  have known : EditScripts.Invoked (Push.beforeBorrow negative) Push.borrowCall
      (.normal (.primitive (.number .posZero)),Push.afterBorrow negative) := by
    apply (EditScripts.call_iff ..).mp
    cases negative <;> rfl
  exact ⟨fun actual => actual.deterministic known,fun eq => eq.symm ▸ known⟩

theorem Push.observed (negative : Bool) :
    let h := Push.beforeBorrow negative
    let t := Push.afterBorrow negative
    Push.checkLength.eval h = some (.primitive (Push.prior negative),h) ∧
    Push.checkLength.eval t = some (.primitive (.number .posZero),t) ∧
    Test262.SearchEffects.lookup h "obj" = Test262.SearchEffects.lookup t "obj" ∧
    (EditScripts.Expr.absent "obj" (Objects.Assign.indexKey 0)).eval t =
      some (.primitive (.flag true),t) := by
  cases negative <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.borrowed_call
#print axioms JsProof.JSCert.Source.Push.observed
