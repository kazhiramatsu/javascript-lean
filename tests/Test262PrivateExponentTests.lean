import Test262PrivateExponent
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.PrivateExponent.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def data (op rhs expected stored : String) :=
  "class C{#field=10;compoundAssignment(){return this.#field" ++ op ++ rhs ++
  ";}fieldValue(){return this.#field;}}const o=new C();assert.sameValue(o.compoundAssignment()," ++
  expected ++ ",'result');assert.sameValue(o.fieldValue()," ++ stored ++ ",'field');"

theorem selected : test (data "**=" "3" "1000" "1000") = true := by kernel_rfl
theorem wrongSaved : test (data "**=" "3" "1000" "1001") = false := by kernel_rfl
theorem changedOp : test (data "*=" "3" "1000" "1000") = false := by kernel_rfl
theorem changedRhs : test (data "**=" "2" "1000" "1000") = false := by kernel_rfl
theorem wrongResult : test (data "**=" "3" "999" "1000") = false := by kernel_rfl
theorem setter : check .capture = true := by kernel_rfl
theorem adjacentRefutes : ¬Accepted .capture (substitute (fun x _ => x) adjacent) :=
  other_policy _ _
theorem restored : Accepted .data (substitute (fun x _ => x) (.ofNat 1000)) :=
  exact_policy _ _


end JsProof.Test262.PrivateExponent.Tests

#print axioms JsProof.Test262.PrivateExponent.Tokens
#print axioms JsProof.Test262.PrivateExponent.lex
#print axioms JsProof.Test262.PrivateExponent.Program
#print axioms JsProof.Test262.PrivateExponent.num
#print axioms JsProof.Test262.PrivateExponent.Program.expand
#print axioms JsProof.Test262.PrivateExponent.member
#print axioms JsProof.Test262.PrivateExponent.project
#print axioms JsProof.Test262.PrivateExponent.project_iff
#print axioms JsProof.Test262.PrivateExponent.parse
#print axioms JsProof.Test262.PrivateExponent.parse_iff
#print axioms JsProof.Test262.PrivateExponent.origin
#print axioms JsProof.Test262.PrivateExponent.address
#print axioms JsProof.Test262.PrivateExponent.heap
#print axioms JsProof.Test262.PrivateExponent.sink
#print axioms JsProof.Test262.PrivateExponent.after
#print axioms JsProof.Test262.PrivateExponent.made
#print axioms JsProof.Test262.PrivateExponent.installed
#print axioms JsProof.Test262.PrivateExponent.read
#print axioms JsProof.Test262.PrivateExponent.written
#print axioms JsProof.Test262.PrivateExponent.stored
#print axioms JsProof.Test262.PrivateExponent.other_slot
#print axioms JsProof.Test262.PrivateExponent.readback
#print axioms JsProof.Test262.PrivateExponent.same_getter
#print axioms JsProof.Test262.PrivateExponent.new_value
#print axioms JsProof.Test262.PrivateExponent.operand
#print axioms JsProof.Test262.PrivateExponent.steps
#print axioms JsProof.Test262.PrivateExponent.Executes
#print axioms JsProof.Test262.PrivateExponent.old
#print axioms JsProof.Test262.PrivateExponent.executes
#print axioms JsProof.Test262.PrivateExponent.representable
#print axioms JsProof.Test262.PrivateExponent.exact_result
#print axioms JsProof.Test262.PrivateExponent.Accepted
#print axioms JsProof.Test262.PrivateExponent.accepted_iff
#print axioms JsProof.Test262.PrivateExponent.substitute
#print axioms JsProof.Test262.PrivateExponent.adjacent
#print axioms JsProof.Test262.PrivateExponent.adjacent_bits
#print axioms JsProof.Test262.PrivateExponent.unchanged
#print axioms JsProof.Test262.PrivateExponent.exact_policy
#print axioms JsProof.Test262.PrivateExponent.other_policy
#print axioms JsProof.Test262.PrivateExponent.not_known
#print axioms JsProof.Test262.PrivateExponent.not_unconditional
#print axioms JsProof.Test262.PrivateExponent.check
#print axioms JsProof.Test262.PrivateExponent.checked
#print axioms JsProof.Test262.PrivateExponent.Findings
#print axioms JsProof.Test262.PrivateExponent.findings
#print axioms JsProof.Test262.PrivateExponent.Diagnostic
#print axioms JsProof.Test262.PrivateExponent.diagnostic_both
#print axioms JsProof.Test262.PrivateExponent.replay
#print axioms JsProof.Test262.PrivateExponent.Diagnostic.requires_exactness
#print axioms JsProof.Test262.PrivateExponent.Tests.selected
#print axioms JsProof.Test262.PrivateExponent.Tests.wrongSaved
#print axioms JsProof.Test262.PrivateExponent.Tests.changedOp
#print axioms JsProof.Test262.PrivateExponent.Tests.changedRhs
#print axioms JsProof.Test262.PrivateExponent.Tests.wrongResult
#print axioms JsProof.Test262.PrivateExponent.Tests.setter
#print axioms JsProof.Test262.PrivateExponent.Tests.adjacentRefutes
#print axioms JsProof.Test262.PrivateExponent.Tests.restored
