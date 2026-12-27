import Test262DynamicCovered
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicCovered.Tests

private def wrap (s : String) := "assert.throws(TypeError,()=>{new " ++ s ++ "});"
private def request := "import(\"\")"
private def fn := "function(){}"
private def target := wrap ("(" ++ request ++ ")")
private def sequence2 := wrap ("(" ++ fn ++ "," ++ request ++ ");")
private def checkType (label : String) := "assert.sameValue(typeof new(" ++ request ++ "," ++ fn ++ "),'" ++ label ++ "');"
private def text := target ++ sequence2 ++ checkType "object"
private def graph (s : String) : List Modules.File := [⟨"./case.js",s⟩]

theorem yes : ∀ strict, Diagnostic .covered strict (graph text) := both (by kernel_rfl)
theorem uncovered : check (graph (wrap request ++ sequence2 ++ checkType "object")) = false :=
  by kernel_rfl
theorem misordered : check (graph (target ++ wrap ("(" ++ request ++ "," ++ fn ++ ")") ++
    checkType "object")) = false := by kernel_rfl
theorem wrongType : check (graph (target ++ sequence2 ++ checkType "function")) = false :=
  by kernel_rfl
theorem trailing : check (graph (text ++ "import('');")) = false := by kernel_rfl
theorem missingCommaOperand : check (graph (wrap "(import(''),)" ++ sequence2 ++ checkType "object")) =
    false := by kernel_rfl
theorem extraArg : check (graph (wrap "(import(''))()" ++ sequence2 ++ checkType "object")) =
    false := by kernel_rfl
theorem otherRequest : check (graph (wrap "(import('./x.js'))" ++ sequence2 ++ checkType "object")) =
    false := by kernel_rfl

theorem thrownNotObject : assertion {} (.typeOf direct (DynamicActive.Intrinsic.ascii "object")) =
    none := by kernel_rfl
theorem ordinaryNotThrown : assertion {} (.throws leftImport) = none := by kernel_rfl
theorem firstHeap : one.heap = DynamicActive.Intrinsic.realm := rfl
theorem rightCreates : two.heap.nodes.length = one.heap.nodes.length+2 := rfl
theorem leftCreates : final.heap.nodes.length = two.heap.nodes.length+3 := rfl
theorem retainsAll : final.sent.tasks.fresh = 3 := rfl
theorem observed {order s} (ok : Unhandled order s) : s.unhandled ≠ [] := no_clean ok

end JsProof.Test262.DynamicCovered.Tests

#print axioms JsProof.Test262.DynamicCovered.Store
#print axioms JsProof.Test262.DynamicCovered.Candidate
#print axioms JsProof.Test262.DynamicCovered.Candidate.isConstructor
#print axioms JsProof.Test262.DynamicCovered.fn
#print axioms JsProof.Test262.DynamicCovered.prototype
#print axioms JsProof.Test262.DynamicCovered.instanceObject
#print axioms JsProof.Test262.DynamicCovered.create
#print axioms JsProof.Test262.DynamicCovered.ordinary
#print axioms JsProof.Test262.DynamicCovered.construct
#print axioms JsProof.Test262.DynamicCovered.promise_error
#print axioms JsProof.Test262.DynamicCovered.shape
#print axioms JsProof.Test262.DynamicCovered.proto_get
#print axioms JsProof.Test262.DynamicCovered.Constructed
#print axioms JsProof.Test262.DynamicCovered.allocateInstance
#print axioms JsProof.Test262.DynamicCovered.instance_created
#print axioms JsProof.Test262.DynamicCovered.Context
#print axioms JsProof.Test262.DynamicCovered.Atom
#print axioms JsProof.Test262.DynamicCovered.Chain
#print axioms JsProof.Test262.DynamicCovered.emit
#print axioms JsProof.Test262.DynamicCovered.make
#print axioms JsProof.Test262.DynamicCovered.atom
#print axioms JsProof.Test262.DynamicCovered.eval
#print axioms JsProof.Test262.DynamicCovered.next
#print axioms JsProof.Test262.DynamicCovered.candidate
#print axioms JsProof.Test262.DynamicCovered.effect
#print axioms JsProof.Test262.DynamicCovered.Chain.split
#print axioms JsProof.Test262.DynamicCovered.evaluates
#print axioms JsProof.Test262.DynamicCovered.Answer
#print axioms JsProof.Test262.DynamicCovered.evaluateNew
#print axioms JsProof.Test262.DynamicCovered.refused
#print axioms JsProof.Test262.DynamicCovered.created
#print axioms JsProof.Test262.DynamicCovered.allowed
#print axioms JsProof.Test262.DynamicCovered.Probe
#print axioms JsProof.Test262.DynamicCovered.Observation
#print axioms JsProof.Test262.DynamicCovered.assertion
#print axioms JsProof.Test262.DynamicCovered.execute
#print axioms JsProof.Test262.DynamicCovered.direct
#print axioms JsProof.Test262.DynamicCovered.rightImport
#print axioms JsProof.Test262.DynamicCovered.leftImport
#print axioms JsProof.Test262.DynamicCovered.expected
#print axioms JsProof.Test262.DynamicCovered.checks
#print axioms JsProof.Test262.DynamicCovered.one
#print axioms JsProof.Test262.DynamicCovered.two
#print axioms JsProof.Test262.DynamicCovered.three
#print axioms JsProof.Test262.DynamicCovered.final
#print axioms JsProof.Test262.DynamicCovered.Traced
#print axioms JsProof.Test262.DynamicCovered.traced
#print axioms JsProof.Test262.DynamicCovered.operand
#print axioms JsProof.Test262.DynamicCovered.chain
#print axioms JsProof.Test262.DynamicCovered.covered
#print axioms JsProof.Test262.DynamicCovered.catches
#print axioms JsProof.Test262.DynamicCovered.typeCheck
#print axioms JsProof.Test262.DynamicCovered.decode
#print axioms JsProof.Test262.DynamicCovered.script
#print axioms JsProof.Test262.DynamicCovered.Parsed
#print axioms JsProof.Test262.DynamicCovered.parsed
#print axioms JsProof.Test262.DynamicCovered.ids
#print axioms JsProof.Test262.DynamicCovered.path
#print axioms JsProof.Test262.DynamicCovered.requests
#print axioms JsProof.Test262.DynamicCovered.pending
#print axioms JsProof.Test262.DynamicCovered.available
#print axioms JsProof.Test262.DynamicCovered.separate
#print axioms JsProof.Test262.DynamicCovered.Unhandled
#print axioms JsProof.Test262.DynamicCovered.all_orders
#print axioms JsProof.Test262.DynamicCovered.no_clean
#print axioms JsProof.Test262.DynamicCovered.result
#print axioms JsProof.Test262.DynamicCovered.Kind
#print axioms JsProof.Test262.DynamicCovered.check
#print axioms JsProof.Test262.DynamicCovered.Observed
#print axioms JsProof.Test262.DynamicCovered.Diagnostic
#print axioms JsProof.Test262.DynamicCovered.both
#print axioms JsProof.Test262.DynamicCovered.Tests.yes
#print axioms JsProof.Test262.DynamicCovered.Tests.uncovered
#print axioms JsProof.Test262.DynamicCovered.Tests.misordered
#print axioms JsProof.Test262.DynamicCovered.Tests.wrongType
#print axioms JsProof.Test262.DynamicCovered.Tests.trailing
#print axioms JsProof.Test262.DynamicCovered.Tests.missingCommaOperand
#print axioms JsProof.Test262.DynamicCovered.Tests.extraArg
#print axioms JsProof.Test262.DynamicCovered.Tests.otherRequest
#print axioms JsProof.Test262.DynamicCovered.Tests.thrownNotObject
#print axioms JsProof.Test262.DynamicCovered.Tests.ordinaryNotThrown
#print axioms JsProof.Test262.DynamicCovered.Tests.firstHeap
#print axioms JsProof.Test262.DynamicCovered.Tests.rightCreates
#print axioms JsProof.Test262.DynamicCovered.Tests.leftCreates
#print axioms JsProof.Test262.DynamicCovered.Tests.retainsAll
#print axioms JsProof.Test262.DynamicCovered.Tests.observed
