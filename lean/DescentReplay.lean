import DescentProtocol
import Lean.Elab.Term

/- The elaborator supplies only plain candidate data. Both readers,
   the reconstructed declaration, the exact domain, the cost, the
   arithmetic decision and the witness are rechecked by the kernel.
   User strings never become Lean code. -/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open JsProof.Descent
namespace CheckedDescent

def file := include_str "module.txt"
def source := include_str "source.mjs"
def spec := include_str "contract.json"

elab "descentSnapshot%" : term => do
  let (name, src, contract) ← readInputs
  match frontend name src contract with
  | .error d => throwError d.code
  | .ok p => return Lean.toExpr (p, ticket p)

def snapshot : Program × Ticket := descentSnapshot%
def program := snapshot.1
def observed := snapshot.2

theorem parsed : Source.Corresponds source program.declaration := by rfl
theorem specified : Spec.parseOne file spec = .ok program.entry := by rfl
theorem linked : link program.offset program.declaration program.entry = .ok program := by rfl

theorem binding : Bound file source spec program :=
  ⟨parsed, specified, by rfl, by decide +kernel, linked⟩

theorem reduced : ticket program = observed := by rfl

theorem module_claims : FromSource file source spec program observed :=
  source_claims binding reduced

theorem file_result : FileResult file source spec program observed :=
  module_claims.file_result

def echo : IO Unit := IO.println ("data " ++ (Lean.Json.mkObj [
  ("file", .str file), ("source", .str source), ("spec", .str spec),
  ("result", resultJson program observed)]).compress)

end CheckedDescent

#print axioms CheckedDescent.binding
#print axioms CheckedDescent.reduced
#print axioms CheckedDescent.module_claims
#print axioms CheckedDescent.file_result
#eval CheckedDescent.echo
