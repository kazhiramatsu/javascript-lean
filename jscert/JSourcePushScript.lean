import JSourcePushCompare

/-! Parse and run the two self-contained zero-argument push programs with the pinned script reader. -/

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

def Push.source (freeze : Bool) :=
  "var array = [];\n" ++ (if freeze then "Object.freeze(array);\n"
    else "Object.defineProperty(array, \"length\", { writable: false });\n") ++
    "assert.throws(TypeError, function() { array.push(); });\n" ++
    "assert(!array.hasOwnProperty(0));\nassert.sameValue(array.length, 0);\n"

def Push.tokens (freeze : Bool) : JsProof.Test262.Lex.Tokens :=
  match ArrayScan.lexAll (Push.source freeze) with
  | .ok ts => ts
  | _ => []

def Push.program (freeze : Bool) :=
  (EditScripts.parse (Push.tokens freeze)).getD []

theorem Push.scanned (freeze : Bool) :
    ArrayScan.lexAll (Push.source freeze) = .ok (Push.tokens freeze) := by
  cases freeze <;> rfl

theorem Push.parsed (freeze : Bool) :
    EditScripts.parse (Push.tokens freeze) = some (Push.program freeze) := by
  cases freeze <;> rfl

theorem Push.steps (freeze : Bool) :
    (Push.program freeze).take 3 =
      Push.setup freeze ++ [.throws .typeError Push.methodCall] := by
  cases freeze <;> rfl

theorem Push.passes (freeze strict : Bool) :
    EditScripts.Pass strict (script strict (Push.source freeze)) := by
  apply EditScripts.pass (src := Push.source freeze) (header := "") (body := Push.source freeze)
    (by simp) rfl (Push.scanned freeze) (Push.parsed freeze)
  · intro empty
    have first := Push.steps freeze
    rw [empty] at first
    cases first
  · cases freeze <;> rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.scanned
#print axioms JsProof.JSCert.Source.Push.parsed
#print axioms JsProof.JSCert.Source.Push.steps
#print axioms JsProof.JSCert.Source.Push.passes
