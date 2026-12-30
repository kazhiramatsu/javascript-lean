import Test262OperatorBoxesDynamic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.OperatorBoxesDynamic.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : construct (fun _ => false) zero .function = none := by kernel_rfl
example : check (fun _ => false) (fun _ => zero) 0 [⟨.date false,false⟩,⟨.function,false⟩] = false := by kernel_rfl
example : check (fun _ => false) (fun _ => zero) 0 [⟨.date true,false⟩] = true := by kernel_rfl
example : inspect "if (!(new Object()) !== false) { throw new Test262Error('diagnose' + (!(new Object()))); }" = some true := by kernel_rfl
example : inspect "if (!(new String('abc')) !== false) { throw new Test262Error('diagnose' + (!(new String('abc')))); }" = some true := by kernel_rfl
example : inspect "if (!(new Number(Number.NaN)) !== false) { throw new Test262Error('diagnose' + (!(new Number(Number.NaN)))); }" = some true := by kernel_rfl
example : inspect "if (!(new String()) !== false) { throw new Test262Error('diagnose' + (!(new String()))); }" = some true := by kernel_rfl
example : inspect "if (!(new Boolean()) !== false) { throw new Test262Error('diagnose' + (!(new Boolean()))); }" = some true := by kernel_rfl
example : inspect "if (!(new Date()) !== false) { throw new Test262Error('diagnose' + (!(new Date()))); }" = some true := by kernel_rfl
example : inspect "if (!(new Number(-0)) !== false) { throw new Test262Error('diagnose' + (!(new Number(-0)))); }" = some true := by kernel_rfl
example : inspect "if (!(new Boolean(false)) !== false) { throw new Test262Error('diagnose' + (!(new Boolean(false)))); }" = some true := by kernel_rfl
example : inspect "if (!(new Number(Number.NEGATIVE_INFINITY)) !== false) { throw new Test262Error('diagnose' + (!(new Number(Number.NEGATIVE_INFINITY)))); }" = some true := by kernel_rfl
example : inspect "if (!(new Array()) !== false) { throw new Test262Error('diagnose' + (!(new Array()))); }" = some true := by kernel_rfl
example : inspect "if (!(new Boolean(true)) !== false) { throw new Test262Error('diagnose' + (!(new Boolean(true)))); }" = some true := by kernel_rfl
example : inspect "if (!(new Number(0)) !== false) { throw new Test262Error('diagnose' + (!(new Number(0)))); }" = some true := by kernel_rfl
example : inspect "if (!(new Number()) !== false) { throw new Test262Error('diagnose' + (!(new Number()))); }" = some true := by kernel_rfl
example : inspect "if (!(new Date(0)) !== false) { throw new Test262Error('diagnose' + (!(new Date(0)))); }" = some true := by kernel_rfl
example : inspect "if (!(new Number(-1)) !== false) { throw new Test262Error('diagnose' + (!(new Number(-1)))); }" = some true := by kernel_rfl
example : inspect "if (!(new Number(Number.POSITIVE_INFINITY)) !== false) { throw new Test262Error('diagnose' + (!(new Number(Number.POSITIVE_INFINITY)))); }" = some true := by kernel_rfl
example : inspect "if (!(new Function()) !== false) { throw new Test262Error('diagnose' + (!(new Function()))); }" = some true := by kernel_rfl
example : inspect "if (!(new String('')) !== false) { throw new Test262Error('diagnose' + (!(new String('')))); }" = some true := by kernel_rfl
example : inspect "if (!(new Number(20)) !== false) { throw new Test262Error('diagnose' + (!(new Number(20)))); }" = some true := by kernel_rfl
example : inspect "if (!(new Number()) !== false) { throw new Test262Error('diagnose' + (!(new Number()))); }" = some true := by kernel_rfl
example : inspect "if (!(new Date(1)) !== false) { throw new Test262Error('diagnose' + (!(new Date(1)))); }" = none := by kernel_rfl
example : inspect "if (!(new Function('')) !== false) { throw new Test262Error('diagnose' + (!(new Function('')))); }" = none := by kernel_rfl
example : inspect "if (!(new Function('return 2')) !== false) { throw new Test262Error('diagnose' + (!(new Function('return 2')))); }" = none := by kernel_rfl
example : inspect "if (!(new Function(0)) !== false) { throw new Test262Error('diagnose' + (!(new Function(0)))); }" = none := by kernel_rfl
example : inspect "if (!(new Function(,)) !== false) { throw new Test262Error('diagnose' + (!(new Function(,)))); }" = none := by kernel_rfl
example : inspect "if (!(new Array(1)) !== false) { throw new Test262Error('diagnose' + (!(new Array(1)))); }" = none := by kernel_rfl
example : inspect "if (!(new Array(0)) !== false) { throw new Test262Error('diagnose' + (!(new Array(0)))); }" = none := by kernel_rfl
example : inspect "if (!(new Object(true)) !== false) { throw new Test262Error('diagnose' + (!(new Object(true)))); }" = none := by kernel_rfl
example : inspect "if (!(new Number(x)) !== false) { throw new Test262Error('diagnose' + (!(new Number(x)))); }" = none := by kernel_rfl
example : inspect "if (!(new Proxy()) !== false) { throw new Test262Error('diagnose' + (!(new Proxy()))); }" = none := by kernel_rfl
example : inspect "if (!(new Date) !== false) { throw new Test262Error('diagnose' + (!(new Date))); }" = none := by kernel_rfl
example : inspect "if (!(new Boolean(true,false)) !== false) { throw new Test262Error('diagnose' + (!(new Boolean(true,false)))); }" = none := by kernel_rfl
example : inspect "if (!(new Date()) !== true) { throw new Test262Error('diagnose' + (!(new Date()))); }" = some false := by kernel_rfl
example : inspect "if (!(new Function()) !== true) { throw new Test262Error('diagnose' + (!(new Function()))); }" = some false := by kernel_rfl
example : inspect "if (!(new Function()) !== false) { throw new Test262Error('diagnose' + (!(new Function('return 2')))); }" = none := by kernel_rfl
example : inspect "if (!(new Function()) !== false) { throw\nnew Test262Error('diagnose' + (!(new Function()))); }" = none := by kernel_rfl
example : inspect "if (! !(new Function()) !== false) { throw new Test262Error('diagnose' + (!(new Function()))); }" = none := by kernel_rfl
example : inspect "if (!(new Date()) !== false) { throw new Test262Error('diagnose' + (!(new Date()))); }if (!(new Number(-0)) !== false) { throw new Test262Error('diagnose' + (!(new Number(-0)))); }if (!(new Function()) !== false) { throw new Test262Error('diagnose' + (!(new Function()))); }" = some true := by kernel_rfl
example : inspect "if (!(new Date()) !== false) { throw new Test262Error('diagnose' + (!(new Date()))); } void 1;" = none := by kernel_rfl
example : inspect "" = none := by kernel_rfl

end JsProof.Test262.OperatorBoxesDynamic.Tests

#print axioms JsProof.Test262.OperatorBoxesDynamic.source
#print axioms JsProof.Test262.OperatorBoxesDynamic.builder
#print axioms JsProof.Test262.OperatorBoxesDynamic.before
#print axioms JsProof.Test262.OperatorBoxesDynamic.code
#print axioms JsProof.Test262.OperatorBoxesDynamic.allow
#print axioms JsProof.Test262.OperatorBoxesDynamic.permitted
#print axioms JsProof.Test262.OperatorBoxesDynamic.blocked
#print axioms JsProof.Test262.OperatorBoxesDynamic.created
#print axioms JsProof.Test262.OperatorBoxesDynamic.dates
#print axioms JsProof.Test262.OperatorBoxesDynamic.stamp
#print axioms JsProof.Test262.OperatorBoxesDynamic.object
#print axioms JsProof.Test262.OperatorBoxesDynamic.made
#print axioms JsProof.Test262.OperatorBoxesDynamic.fresh
#print axioms JsProof.Test262.OperatorBoxesDynamic.zero
#print axioms JsProof.Test262.OperatorBoxesDynamic.Request
#print axioms JsProof.Test262.OperatorBoxesDynamic.allocated
#print axioms JsProof.Test262.OperatorBoxesDynamic.allocated_iff
#print axioms JsProof.Test262.OperatorBoxesDynamic.construct
#print axioms JsProof.Test262.OperatorBoxesDynamic.Built
#print axioms JsProof.Test262.OperatorBoxesDynamic.construct_iff
#print axioms JsProof.Test262.OperatorBoxesDynamic.uniform
#print axioms JsProof.Test262.OperatorBoxesDynamic.deny
#print axioms JsProof.Test262.OperatorBoxesDynamic.Row
#print axioms JsProof.Test262.OperatorBoxesDynamic.Program
#print axioms JsProof.Test262.OperatorBoxesDynamic.Clock
#print axioms JsProof.Test262.OperatorBoxesDynamic.test
#print axioms JsProof.Test262.OperatorBoxesDynamic.Observed
#print axioms JsProof.Test262.OperatorBoxesDynamic.test_iff
#print axioms JsProof.Test262.OperatorBoxesDynamic.Accepted
#print axioms JsProof.Test262.OperatorBoxesDynamic.check
#print axioms JsProof.Test262.OperatorBoxesDynamic.checked
#print axioms JsProof.Test262.OperatorBoxesDynamic.approved
#print axioms JsProof.Test262.OperatorBoxesDynamic.Runs
#print axioms JsProof.Test262.OperatorBoxesDynamic.every_clock
#print axioms JsProof.Test262.OperatorBoxesDynamic.approved_iff
#print axioms JsProof.Test262.OperatorBoxesDynamic.denied
#print axioms JsProof.Test262.OperatorBoxesDynamic.lex
#print axioms JsProof.Test262.OperatorBoxesDynamic.Read.request
#print axioms JsProof.Test262.OperatorBoxesDynamic.Read.operand
#print axioms JsProof.Test262.OperatorBoxesDynamic.Read.row
#print axioms JsProof.Test262.OperatorBoxesDynamic.Read.more
#print axioms JsProof.Test262.OperatorBoxesDynamic.parse
#print axioms JsProof.Test262.OperatorBoxesDynamic.Pass
#print axioms JsProof.Test262.OperatorBoxesDynamic.verified
#print axioms JsProof.Test262.OperatorBoxesDynamic.Pass.replay
