import JSourcePushLocked
import Test262Edit

/-! Exercise both zero-length push cases in the same ArrayUpdate machine used by the pinned Edit scripts. -/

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


set_option exponentiation.threshold 4096
open JsProof.Test262

def Push.setup (freeze : Bool) : List EditScripts.Statement :=
  [.bind true "array" (.input (.basic (.array []))),
   if freeze then .restrictObject "array" true else .lock "array"]

def Push.methodCall : EditScripts.Call :=
  ⟨.ends .push, .basic (.basic (.name "array")), none, []⟩

def Push.base (freeze : Bool) :=
  (EditScripts.execute EditScripts.initial (Push.setup freeze)).getD EditScripts.initial

def Push.first : EditScripts.Expr := .absent "array" (Objects.Assign.indexKey 0)
def Push.size : EditScripts.Expr :=
  .input (.basic (.read (.name "array") (.key Objects.Assign.lengthKey)))

theorem Push.setup_ok (freeze : Bool) :
    EditScripts.execute EditScripts.initial (Push.setup freeze) = some (Push.base freeze) := by
  cases freeze <;> rfl

theorem Push.pinned_failed (freeze : Bool) :
    EditScripts.Invoked (Push.base freeze) Push.methodCall (.typeError,Push.base freeze) := by
  apply (EditScripts.call_iff ..).mp
  cases freeze <;> rfl

theorem Push.pinned_frame (freeze : Bool) :
    Push.first.eval (Push.base freeze) = some (.primitive (.flag true),Push.base freeze) ∧
    Push.size.eval (Push.base freeze) = some (.primitive (.number .posZero),Push.base freeze) := by
  cases freeze <;> constructor <;> rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.setup_ok
#print axioms JsProof.JSCert.Source.Push.pinned_failed
#print axioms JsProof.JSCert.Source.Push.pinned_frame
