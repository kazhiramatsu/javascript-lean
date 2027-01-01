import FlowSpecs
import Lean.Elab.Term
import Test262Reflexivity

/-! The reifier proposes a concrete AST. Only reduction of the parser
on the included source can establish the binding. -/
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace FlowInput

def source := include_str "source.mjs"

elab "flowProgram%" : term => do
  let src ← IO.FS.readFile "source.mjs"
  match JsProof.Flow.parse src with
  | .ok m => return Lean.toExpr m
  | .error d => throwError "{d.code} {d.message} at byte {d.offset.getD 0}"

def program : JsProof.Flow.Module := flowProgram%

theorem binding : JsProof.Flow.parse source = .ok program := by kernel_rfl

end FlowInput
