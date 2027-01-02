import JSourcePushEffectSample

/-! Two borrowed push calls convert the receiver length. Both yield positive zero in the modern array model. -/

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

def Push.borrowed (negative : Bool) :=
  "var obj = { length: " ++ (if negative then "-1" else "undefined") ++ " };\n" ++
    "obj.push = Array.prototype.push;\n" ++
    "assert.sameValue(obj.push(), 0);\n" ++
    "assert.sameValue(obj.length, 0);\nassert(!obj.hasOwnProperty(0));\n"

def Push.borrowedTokens (negative : Bool) : JsProof.Test262.Lex.Tokens :=
  match ArrayScan.lexAll (Push.borrowed negative) with
  | .ok ts => ts
  | _ => []

def Push.borrowedProgram (negative : Bool) :=
  (EditScripts.parse (Push.borrowedTokens negative)).getD []

theorem Push.borrowed_scan (negative : Bool) :
    ArrayScan.lexAll (Push.borrowed negative) = .ok (Push.borrowedTokens negative) := by
  cases negative <;> rfl

theorem Push.borrowed_parse (negative : Bool) :
    EditScripts.parse (Push.borrowedTokens negative) = some (Push.borrowedProgram negative) := by
  cases negative <;> rfl

theorem Push.borrowed_check (negative : Bool) :
    EditScripts.check (Push.borrowedProgram negative) = true := by
  cases negative <;> rfl

theorem Push.borrowed_pass (negative strict : Bool) :
    EditScripts.Pass strict (script strict (Push.borrowed negative)) := by
  apply EditScripts.pass (src := Push.borrowed negative) (header := "") (body := Push.borrowed negative)
    (by simp) rfl (Push.borrowed_scan negative) (Push.borrowed_parse negative)
    _ (Push.borrowed_check negative)
  intro empty
  have checked := Push.borrowed_check negative
  rw [empty] at checked
  cases checked

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.borrowed_scan
#print axioms JsProof.JSCert.Source.Push.borrowed_parse
#print axioms JsProof.JSCert.Source.Push.borrowed_check
#print axioms JsProof.JSCert.Source.Push.borrowed_pass
