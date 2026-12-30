import Test262OperatorClock
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.OperatorClock.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : Row.check (.suffix .zero [48]) = true := by kernel_rfl
example : ¬ Passed [55] [57] (.suffix .zero [48]) := changed (by decide)
example (s : JsProof.Values.Text) : Passed s s .twice := (check_iff _ _).mp rfl
example : inspect "var date = new Date(0);\nif (date + date !== date.toString() + date.toString()) {\n  throw new Test262Error('unexpected' + (date + date));\n}" = some true := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = some true := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + false !== date.toString() + 'false') {\n  throw new Test262Error('unexpected' + (date + false));\n}" = some true := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + true !== date.toString() + 'true') {\n  throw new Test262Error('unexpected' + (date + true));\n}" = some true := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + 0 !== date.toString() + '0') {\n  throw new Test262Error('unexpected' + (date + 0));\n}" = some true := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.toString() + '123') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = some false := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.toString() + '') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = some false := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.toString() + '[object object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = some false := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + 0 !== date.toString() + 'zero') {\n  throw new Test262Error('unexpected' + (date + 0));\n}" = some false := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + false !== date.toString() + 'true') {\n  throw new Test262Error('unexpected' + (date + false));\n}" = some false := by kernel_rfl
example : inspect "var date = new Date(1);\nif (date + new Object() !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date();\nif (date + new Object() !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var Date = new Date(0);\nif (date + new Object() !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() != date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() === date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date - new Object() !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (Date + new Object() !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.valueOf() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.toString(0) + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + Object !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object(0) !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.toString() + '[object Object]') {\n  throw\nnew Test262Error('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.toString() + '[object Object]') {\n  throw new Test262Error.call('unexpected' + (date + new Object()));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object(0)));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n} date;" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + new Object() !== date.toString() + '[object Object]') {\n  throw new Test262Error('unexpected' + (date + new Object()));\n}(" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + date !== date.toString() + 'unexpected') {\n  throw new Test262Error('unexpected' + (date + date));\n}" = none := by kernel_rfl
example : inspect "var date = new Date(0);\nif (date + true !== date.toString() + date.toString()) {\n  throw new Test262Error('unexpected' + (date + true));\n}" = none := by kernel_rfl
example : inspect "" = none := by kernel_rfl

end JsProof.Test262.OperatorClock.Tests

#print axioms JsProof.Test262.OperatorClock.protoId
#print axioms JsProof.Test262.OperatorClock.exoticId
#print axioms JsProof.Test262.OperatorClock.showId
#print axioms JsProof.Test262.OperatorClock.valueId
#print axioms JsProof.Test262.OperatorClock.symbol
#print axioms JsProof.Test262.OperatorClock.proto
#print axioms JsProof.Test262.OperatorClock.initial
#print axioms JsProof.Test262.OperatorClock.receiver
#print axioms JsProof.Test262.OperatorClock.nowId
#print axioms JsProof.Test262.OperatorClock.date
#print axioms JsProof.Test262.OperatorClock.allocated
#print axioms JsProof.Test262.OperatorClock.ready
#print axioms JsProof.Test262.OperatorClock.initialized
#print axioms JsProof.Test262.OperatorClock.methods
#print axioms JsProof.Test262.OperatorClock.called
#print axioms JsProof.Test262.OperatorClock.guarded
#print axioms JsProof.Test262.OperatorClock.honest
#print axioms JsProof.Test262.OperatorClock.wrong
#print axioms JsProof.Test262.OperatorClock.plain
#print axioms JsProof.Test262.OperatorClock.hint
#print axioms JsProof.Test262.OperatorClock.operations
#print axioms JsProof.Test262.OperatorClock.arithmetic
#print axioms JsProof.Test262.OperatorClock.displayed
#print axioms JsProof.Test262.OperatorClock.converted
#print axioms JsProof.Test262.OperatorClock.default_order
#print axioms JsProof.Test262.OperatorClock.Atom
#print axioms JsProof.Test262.OperatorClock.Row
#print axioms JsProof.Test262.OperatorClock.Program
#print axioms JsProof.Test262.OperatorClock.text
#print axioms JsProof.Test262.OperatorClock.Atom.units
#print axioms JsProof.Test262.OperatorClock.Row.units
#print axioms JsProof.Test262.OperatorClock.Row.want
#print axioms JsProof.Test262.OperatorClock.newObject
#print axioms JsProof.Test262.OperatorClock.right
#print axioms JsProof.Test262.OperatorClock.operands
#print axioms JsProof.Test262.OperatorClock.implicitSum
#print axioms JsProof.Test262.OperatorClock.toStringCall
#print axioms JsProof.Test262.OperatorClock.explicitSum
#print axioms JsProof.Test262.OperatorClock.run
#print axioms JsProof.Test262.OperatorClock.plainId
#print axioms JsProof.Test262.OperatorClock.plainTag
#print axioms JsProof.Test262.OperatorClock.spell
#print axioms JsProof.Test262.OperatorClock.request
#print axioms JsProof.Test262.OperatorClock.Row.history
#print axioms JsProof.Test262.OperatorClock.Row.endHeap
#print axioms JsProof.Test262.OperatorClock.zeroText
#print axioms JsProof.Test262.OperatorClock.zeroConcat
#print axioms JsProof.Test262.OperatorClock.zeroCompute
#print axioms JsProof.Test262.OperatorClock.zeroSum
#print axioms JsProof.Test262.OperatorClock.projected
#print axioms JsProof.Test262.OperatorClock.retained
#print axioms JsProof.Test262.OperatorClock.Passed
#print axioms JsProof.Test262.OperatorClock.success
#print axioms JsProof.Test262.OperatorClock.Row.check
#print axioms JsProof.Test262.OperatorClock.check_iff
#print axioms JsProof.Test262.OperatorClock.equal_initial
#print axioms JsProof.Test262.OperatorClock.changed
#print axioms JsProof.Test262.OperatorClock.approved
#print axioms JsProof.Test262.OperatorClock.Executes
#print axioms JsProof.Test262.OperatorClock.exact_run
#print axioms JsProof.Test262.OperatorClock.Runs
#print axioms JsProof.Test262.OperatorClock.approved_iff
#print axioms JsProof.Test262.OperatorClock.timezone
#print axioms JsProof.Test262.OperatorClock.rendered_ok
#print axioms JsProof.Test262.OperatorClock.changed_zone
#print axioms JsProof.Test262.OperatorClock.lex
#print axioms JsProof.Test262.OperatorClock.Read.operand
#print axioms JsProof.Test262.OperatorClock.Read.sum
#print axioms JsProof.Test262.OperatorClock.Read.call
#print axioms JsProof.Test262.OperatorClock.Read.compare
#print axioms JsProof.Test262.OperatorClock.Read.trial
#print axioms JsProof.Test262.OperatorClock.Read.rest
#print axioms JsProof.Test262.OperatorClock.parse
#print axioms JsProof.Test262.OperatorClock.Pass
#print axioms JsProof.Test262.OperatorClock.verified
#print axioms JsProof.Test262.OperatorClock.Pass.replay
