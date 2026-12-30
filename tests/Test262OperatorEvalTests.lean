import Test262OperatorEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.OperatorEval.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : StringEvalVar.inner source = some "x" := by kernel_rfl
example : StringEvalVar.inner (Assignments.ascii "var x = 1") = none := by kernel_rfl
example : ((final false).node 36).bind (fun o => o.own (PrimitiveHome.key "x")) =
    some (Objects.Descriptor.data .undef true true true) := by kernel_rfl
example : final true = initial := by kernel_rfl
example : execute (fun _ => false) false
    ⟨⟨.logical,.primitive (.flag true)⟩,⟨.logical,.primitive (.flag true)⟩,source,
      ⟨.logical,.primitive (.flag true)⟩⟩ = none := by kernel_rfl

example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(eval(\"var x\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\")))); }" = some true := by kernel_rfl
example : inspect "if (undefined + '' !== 'undefined') { throw new Test262Error('counterexample' + (undefined + '')); }\nif (void 0 + '' !== 'undefined') { throw new Test262Error('counterexample' + (void 0 + '')); }\nif (eval(\"var x\") + '' !== 'undefined') { throw new Test262Error('counterexample' + (eval(\"var x\") + '')); }" = some true := by kernel_rfl
example : inspect "if (isNaN(+(undefined)) !== true) { throw new Test262Error('counterexample' + (+(undefined))); }\nif (isNaN(+(void 0)) !== true) { throw new Test262Error('counterexample' + (+(void 0))); }\nif (isNaN(+(eval(\"var x\"))) !== true) { throw new Test262Error('counterexample' + (+(eval(\"var x\")))); }" = some true := by kernel_rfl
example : inspect "if (undefined + '' !== 'undefined') { throw new Test262Error('counterexample' + (undefined + '')); }\nif (void 0 + '' !== 'undefined') { throw new Test262Error('counterexample' + (void 0 + '')); }\nif (eval(\"var \\u0078\") + '' !== 'undefined') { throw new Test262Error('counterexample' + (eval(\"var \\u0078\") + '')); }" = some true := by kernel_rfl
example : inspect "if (!(undefined) !== false) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(eval(\"var x\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\")))); }" = some false := by kernel_rfl
example : inspect "if (isNaN(+(undefined)) !== false) { throw new Test262Error('counterexample' + (+(undefined))); }\nif (isNaN(+(void 0)) !== true) { throw new Test262Error('counterexample' + (+(void 0))); }\nif (isNaN(+(eval(\"var x\"))) !== true) { throw new Test262Error('counterexample' + (+(eval(\"var x\")))); }" = some false := by kernel_rfl
example : inspect "if (undefined + '' !== 'null') { throw new Test262Error('counterexample' + (undefined + '')); }\nif (void 0 + '' !== 'undefined') { throw new Test262Error('counterexample' + (void 0 + '')); }\nif (eval(\"var x\") + '' !== 'undefined') { throw new Test262Error('counterexample' + (eval(\"var x\") + '')); }" = some false := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(eval(\"var z\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var z\")))); }" = some false := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(eval(\"var x = 1\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x = 1\")))); }" = some false := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(eval(\"let x\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"let x\")))); }" = some false := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(eval(\"var x; x = 1\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x; x = 1\")))); }" = some false := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(eval(\"var x\\n;\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\\n;\")))); }" = some false := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(eval(\"var ev\\u0061l\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var ev\\u0061l\")))); }" = some false := by kernel_rfl
example : inspect "if (Number.isNaN(+(undefined)) !== true) { throw new Test262Error('counterexample' + (+(undefined))); }\nif (Number.isNaN(+(void 0)) !== true) { throw new Test262Error('counterexample' + (+(void 0))); }\nif (Number.isNaN(+(eval(\"var x\"))) !== true) { throw new Test262Error('counterexample' + (+(eval(\"var x\")))); }" = none := by kernel_rfl
example : inspect "if (isNaN(+(undefined)) != true) { throw new Test262Error('counterexample' + (+(undefined))); }\nif (isNaN(+(void 0)) !== true) { throw new Test262Error('counterexample' + (+(void 0))); }\nif (isNaN(+(eval(\"var x\"))) !== true) { throw new Test262Error('counterexample' + (+(eval(\"var x\")))); }" = none := by kernel_rfl
example : inspect "if (undefined + '' !== 'undefined') { throw new Test262Error('counterexample' + (undefined + '')); }\nif (void 0 + '' !== 'undefined') { throw new Test262Error('counterexample' + (void 0 + '')); }\nif (eval(\"var x\") + '' !== 'undefined') { throw new Test262Error('counterexample' + (eval(\"var x\") + '')); };" = none := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw\nnew Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(eval(\"var x\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\")))); }" = none := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(indirect(\"var x\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\")))); }" = none := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(void 0))); }\nif (!(eval(\"var y\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\")))); }" = none := by kernel_rfl
example : inspect "if (isNaN(+(undefined)) !== true) { throw new Test262Error('counterexample' + (+(undefined))); }\nif (isNaN(+(void 0)) !== true) { throw new Test262Error('counterexample' + (+(void 0))); }\nif (isNaN(+(eval(\"var y\"))) !== true) { throw new Test262Error('counterexample' + (+(eval(\"var x\")))); }" = none := by kernel_rfl
example : inspect "if (undefined + '' !== 'undefined') { throw new Test262Error('counterexample' + (undefined + '')); }\nif (void 1 + '' !== 'undefined') { throw new Test262Error('counterexample' + (void 1 + '')); }\nif (eval(\"var x\") + '' !== 'undefined') { throw new Test262Error('counterexample' + (eval(\"var x\") + '')); }" = none := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(eval(\"var x\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\")))); }" = some true := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== false) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(eval(\"var x\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\")))); }" = some false := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(eval(\"var x\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\")))); }" = none := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\")))); }\nif (!(eval(\"var x\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var x\")))); }" = none := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(eval(\"var x\")) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }" = none := by kernel_rfl
example : inspect "if (!(undefined) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(void 0) !== true) { throw new Test262Error('counterexample' + (!(undefined))); }\nif (!(eval(\"var x\")) !== true) { throw new Test262Error('counterexample' + (!(eval(\"var y\")))); }" = none := by kernel_rfl

end JsProof.Test262.OperatorEval.Tests

#print axioms JsProof.Test262.OperatorEval.initial
#print axioms JsProof.Test262.OperatorEval.source
#print axioms JsProof.Test262.OperatorEval.enabled
#print axioms JsProof.Test262.OperatorEval.read
#print axioms JsProof.Test262.OperatorEval.globals
#print axioms JsProof.Test262.OperatorEval.declared
#print axioms JsProof.Test262.OperatorEval.final
#print axioms JsProof.Test262.OperatorEval.parsed_inner
#print axioms JsProof.Test262.OperatorEval.introduction
#print axioms JsProof.Test262.OperatorEval.separate
#print axioms JsProof.Test262.OperatorEval.direct
#print axioms JsProof.Test262.OperatorEval.retained
#print axioms JsProof.Test262.OperatorEval.Method
#print axioms JsProof.Test262.OperatorEval.prepare
#print axioms JsProof.Test262.OperatorEval.Prepared
#print axioms JsProof.Test262.OperatorEval.prepared
#print axioms JsProof.Test262.OperatorEval.ready
#print axioms JsProof.Test262.OperatorEval.V
#print axioms JsProof.Test262.OperatorEval.apply
#print axioms JsProof.Test262.OperatorEval.Method.answer
#print axioms JsProof.Test262.OperatorEval.Converted
#print axioms JsProof.Test262.OperatorEval.computed
#print axioms JsProof.Test262.OperatorEval.Check
#print axioms JsProof.Test262.OperatorEval.Program
#print axioms JsProof.Test262.OperatorEval.step
#print axioms JsProof.Test262.OperatorEval.execute
#print axioms JsProof.Test262.OperatorEval.Observed
#print axioms JsProof.Test262.OperatorEval.Runs
#print axioms JsProof.Test262.OperatorEval.step_iff
#print axioms JsProof.Test262.OperatorEval.binding
#print axioms JsProof.Test262.OperatorEval.discard
#print axioms JsProof.Test262.OperatorEval.execute_iff
#print axioms JsProof.Test262.OperatorEval.denied
#print axioms JsProof.Test262.OperatorEval.approved
#print axioms JsProof.Test262.OperatorEval.checked_iff
#print axioms JsProof.Test262.OperatorEval.approved_iff
#print axioms JsProof.Test262.OperatorEval.Lex.read
#print axioms JsProof.Test262.OperatorEval.Lex.scan
#print axioms JsProof.Test262.OperatorEval.Lex.Scanned
#print axioms JsProof.Test262.OperatorEval.lex
#print axioms JsProof.Test262.OperatorEval.scanned
#print axioms JsProof.Test262.OperatorEval.Read.argument
#print axioms JsProof.Test262.OperatorEval.Read.expr
#print axioms JsProof.Test262.OperatorEval.Read.operation
#print axioms JsProof.Test262.OperatorEval.Read.expected
#print axioms JsProof.Test262.OperatorEval.Read.same
#print axioms JsProof.Test262.OperatorEval.Read.diagnostic
#print axioms JsProof.Test262.OperatorEval.Read.diagnostic_equivalent
#print axioms JsProof.Test262.OperatorEval.Read.row
#print axioms JsProof.Test262.OperatorEval.parse
#print axioms JsProof.Test262.OperatorEval.Pass
#print axioms JsProof.Test262.OperatorEval.verified
#print axioms JsProof.Test262.OperatorEval.Pass.replay
