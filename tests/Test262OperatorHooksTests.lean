import Test262OperatorHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.OperatorHooks.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (+object !== 7) { throw new Test262Error('bad' + (+object)); }" = some true := by kernel_rfl
example : inspect "var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (~object !== -8) { throw new Test262Error('bad' + (~object)); }" = some true := by kernel_rfl
example : inspect "var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (-object !== -7) { throw new Test262Error('bad' + (-object)); }" = some true := by kernel_rfl
example : inspect "var object = {valueOf: function() {throw \"marker\"}, toString: function() {return 9}};if (!object !== false) { throw new Test262Error('bad' + (!object)); }" = some true := by kernel_rfl
example : inspect "var object = {toString: function() {return 2}};if (+object !== 2) { throw new Test262Error('bad' + (+object)); }" = some true := by kernel_rfl
example : inspect "var object = {valueOf: function() {return {}}, toString: function() {return 2}}\nif (+object !== 2) { throw new Test262Error('bad' + (+object)); }" = some true := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (+object !== 7) { throw new Test262Error('bad' + (+object)); } } catch (e) { if (e === \"tag\") { throw new Test262Error('bad'); } else { throw new Test262Error('bad' + (e)); } }" = some true := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return {}}, toString: function() {throw \"marker\"}}; +object; throw new Test262Error('bad' + (+object)); } catch (e) { if (e !== \"marker\") { throw new Test262Error('bad' + (e)); } }" = some true := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return {}}, toString: function() {return {}}}; ~object; throw new Test262Error('bad' + (e)); } catch (e) { if ((e instanceof TypeError) !== true) { throw new Test262Error('bad' + (e)); } }" = some true := by kernel_rfl
example : inspect "if (-8 >>> {toString: function() {return 2}} !== 1073741822) { throw new Test262Error('bad' + (-8 >>> {toString: function() {return 2}})); }" = some true := by kernel_rfl
example : inspect "try { -8 >> {valueOf: function() {throw \"marker\"}, toString: function() {return 9}}; throw new Test262Error('bad' + (-8 >> {valueOf: function() {throw \"marker\"}, toString: function() {return 9}})); } catch (e) { if (e !== \"marker\") { throw new Test262Error('bad' + (e)); } }" = some true := by kernel_rfl
example : inspect "try { -8 >> {valueOf: function() {return {}}, toString: function() {return {}}}; throw new Test262Error('bad' + (-8 >> {valueOf: function() {return {}}, toString: function() {return {}}})); } catch (e) { if ((e instanceof TypeError) !== true) { throw new Test262Error('bad' + (e)); } }" = some true := by kernel_rfl
example : inspect "if ({valueOf: function() {return 7}, toString: function() {throw \"marker\"}} >> 1 !== 3) { throw new Test262Error('bad' + ({valueOf: function() {return 7}, toString: function() {throw \"marker\"}} >> 1)); }" = some true := by kernel_rfl
example : inspect "var object = {valueOf: function() {throw \"marker\"}, toString: function() {return 9}};if (+object !== 7) { throw new Test262Error('bad' + (+object)); }" = some false := by kernel_rfl
example : inspect "var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (~object !== 7) { throw new Test262Error('bad' + (~object)); }" = some false := by kernel_rfl
example : inspect "var object = {valueOf: function() {throw \"marker\"}, toString: function() {return 9}};if (!object !== true) { throw new Test262Error('bad' + (!object)); }" = some false := by kernel_rfl
example : inspect "try { -8 >> {valueOf: function() {throw \"marker\"}, toString: function() {return 9}}; throw new Test262Error('bad' + (-8 >> {valueOf: function() {throw \"marker\"}, toString: function() {return 9}})); } catch (e) { if ((e instanceof TypeError) !== true) { throw new Test262Error('bad' + (e)); } }" = some false := by kernel_rfl
example : inspect "try { -8 >> {valueOf: function() {throw \"marker\"}, toString: function() {return 9}}; throw new Test262Error('bad' + (-8 >> {valueOf: function() {throw \"marker\"}, toString: function() {return 9}})); } catch (e) { if (e !== \"not it\") { throw new Test262Error('bad' + (e)); } }" = some false := by kernel_rfl
example : inspect "try { -8 >> {valueOf: function() {return {}}, toString: function() {return {}}}; throw new Test262Error('bad' + (-8 >> {valueOf: function() {return {}}, toString: function() {return {}}})); } catch (e) { if (e !== \"marker\") { throw new Test262Error('bad' + (e)); } }" = some false := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return {}}, toString: function() {throw \"marker\"}};if (+object !== 7) { throw new Test262Error('bad' + (+object)); } } catch (e) { if (e === \"tag\") { throw new Test262Error('bad'); } else { throw new Test262Error('bad' + (e)); } }" = some false := by kernel_rfl
example : inspect "if (-8 >>> {valueOf: function() {return {}}, toString: function() {return 2}} !== -2) { throw new Test262Error('bad' + (-8 >>> {valueOf: function() {return {}}, toString: function() {return 2}})); }" = some false := by kernel_rfl
example : inspect "try { -8 >> {toString: function() {return 2}}; throw new Test262Error('bad' + (e)); } catch (e) { if ((e instanceof TypeError) !== true) { throw new Test262Error('bad' + (e)); } }" = some false := by kernel_rfl
example : inspect "var object = {valueOf: function() {return\n7}, toString: function() {throw \"marker\"}};if (+object !== 7) { throw new Test262Error('bad' + (+object)); }" = none := by kernel_rfl
example : inspect "var object = {valueOf: function() {return 7}, toString: function() {throw\n\"marker\"}};if (+object !== 7) { throw new Test262Error('bad' + (+object)); }" = none := by kernel_rfl
example : inspect "var object = {valueOfX: function() {return 7}, toString: function() {throw \"marker\"}};if (+object !== 7) { throw new Test262Error('bad' + (+object)); }" = none := by kernel_rfl
example : inspect "var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}} if (+object !== 7) { throw new Test262Error('bad' + (+object)); }" = none := by kernel_rfl
example : inspect "var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (+object ! == 7) { throw new Test262Error('bad' + (+object)); }" = none := by kernel_rfl
example : inspect "try { -8 >> {valueOf: function() {return {}}, toString: function() {return {}}}; throw new Test262Error('bad' + (-8 >> {valueOf: function() {return {}}, toString: function() {return {}}})); } catch (e) { if ((e instanceof TypeError) !== false) { throw new Test262Error('bad' + (e)); } }" = none := by kernel_rfl
example : inspect "try { {valueOf: function() {return {}}, toString: function() {return {}}} >> 1; throw new Test262Error('bad' + ({valueOf: function() {return {}}, toString: function() {return {}}} >> 1)); } catch (e) { if ((e instanceof TypeError) !== true) { throw new Test262Error('bad' + (e)); } }" = none := by kernel_rfl
example : inspect "if (-8 > > {toString: function() {return 2}} !== 1) { throw new Test262Error('bad' + (-8 >> {toString: function() {return 2}})); }" = none := by kernel_rfl
example : inspect "var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (+object !== 7) { throw new Test262Error('bad' + (+object)); };" = none := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (+object !== 7) { throw new Test262Error('bad' + (+object)); } } catch (e) { if (e === \"tag\") { throw new Test262Error('bad'); } then { throw new Test262Error('bad' + (e)); } }" = none := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (~object !== ~7) { throw new Test262Error('bad' + (~object)); } } catch (e) { if (e === ~\"tag\") { throw new Test262Error('bad'); } else { throw new Test262Error('bad' + (e)); } }" = some true := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if ((object >>> 32) !== 7) { throw new Test262Error('bad' + ((object >>> 32))); } } catch (e) { if (e === \"tag\") { throw new Test262Error('bad'); } else { throw new Test262Error('bad' + (e)); } }" = some true := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return {}}, toString: function() {return {}}}; object >>> 0; throw new Test262Error('bad' + (e)); } catch (e) { if ((e instanceof TypeError) !== true) { throw new Test262Error('bad' + (e)); } }" = some true := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (~object !== ~8) { throw new Test262Error('bad' + (~object)); } } catch (e) { if (e === ~\"tag\") { throw new Test262Error('bad'); } else { throw new Test262Error('bad' + (e)); } }" = some false := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if ((object >>> 2) !== 7) { throw new Test262Error('bad' + ((object >>> 32))); } } catch (e) { if (e === \"tag\") { throw new Test262Error('bad'); } else { throw new Test262Error('bad' + (e)); } }" = some false := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if ((unknown >>> 32) !== 7) { throw new Test262Error('bad' + ((object >>> 32))); } } catch (e) { if (e === \"tag\") { throw new Test262Error('bad'); } else { throw new Test262Error('bad' + (e)); } }" = none := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if ((object >>>= 32) !== 7) { throw new Test262Error('bad' + ((object >>> 32))); } } catch (e) { if (e === \"tag\") { throw new Test262Error('bad'); } else { throw new Test262Error('bad' + (e)); } }" = none := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return 7}, toString: function() {throw \"marker\"}};if (~object !== ~7) { throw new Test262Error('bad' + (~object)); } } catch (e) { if (e === ~~\"tag\") { throw new Test262Error('bad'); } else { throw new Test262Error('bad' + (e)); } }" = none := by kernel_rfl
example : inspect "try { var object = {valueOf: function() {return {}}, toString: function() {return {}}}; object >>> variable; throw new Test262Error('bad' + (e)); } catch (e) { if ((e instanceof TypeError) !== true) { throw new Test262Error('bad' + (e)); } }" = none := by kernel_rfl

end JsProof.Test262.OperatorHooks.Tests

#print axioms JsProof.Test262.OperatorHooks.Primitive
#print axioms JsProof.Test262.OperatorHooks.Reply
#print axioms JsProof.Test262.OperatorHooks.Literal
#print axioms JsProof.Test262.OperatorHooks.Visit
#print axioms JsProof.Test262.OperatorHooks.Trace
#print axioms JsProof.Test262.OperatorHooks.Store
#print axioms JsProof.Test262.OperatorHooks.Result
#print axioms JsProof.Test262.OperatorHooks.Answer
#print axioms JsProof.Test262.OperatorHooks.mark
#print axioms JsProof.Test262.OperatorHooks.Primitive.answer
#print axioms JsProof.Test262.OperatorHooks.plain
#print axioms JsProof.Test262.OperatorHooks.alloc
#print axioms JsProof.Test262.OperatorHooks.Reply.answer
#print axioms JsProof.Test262.OperatorHooks.Reply.finish
#print axioms JsProof.Test262.OperatorHooks.Literal.valueOf
#print axioms JsProof.Test262.OperatorHooks.Literal.toStringMethod
#print axioms JsProof.Test262.OperatorHooks.Literal.object
#print axioms JsProof.Test262.OperatorHooks.global
#print axioms JsProof.Test262.OperatorHooks.heap
#print axioms JsProof.Test262.OperatorHooks.world
#print axioms JsProof.Test262.OperatorHooks.deny
#print axioms JsProof.Test262.OperatorHooks.readObject
#print axioms JsProof.Test262.OperatorHooks.call
#print axioms JsProof.Test262.OperatorHooks.ops
#print axioms JsProof.Test262.OperatorHooks.arithmetic
#print axioms JsProof.Test262.OperatorHooks.project
#print axioms JsProof.Test262.OperatorHooks.global_read
#print axioms JsProof.Test262.OperatorHooks.receiver
#print axioms JsProof.Test262.OperatorHooks.converted
#print axioms JsProof.Test262.OperatorHooks.projection
#print axioms JsProof.Test262.OperatorHooks.Literal.trace
#print axioms JsProof.Test262.OperatorHooks.events
#print axioms JsProof.Test262.OperatorHooks.preserved
#print axioms JsProof.Test262.OperatorHooks.throws
#print axioms JsProof.Test262.OperatorHooks.mismatch
#print axioms JsProof.Test262.OperatorHooks.Unary
#print axioms JsProof.Test262.OperatorHooks.Unary.apply
#print axioms JsProof.Test262.OperatorHooks.Mode
#print axioms JsProof.Test262.OperatorHooks.Mode.bound
#print axioms JsProof.Test262.OperatorHooks.op
#print axioms JsProof.Test262.OperatorHooks.number
#print axioms JsProof.Test262.OperatorHooks.lhs
#print axioms JsProof.Test262.OperatorHooks.rhs
#print axioms JsProof.Test262.OperatorHooks.operand
#print axioms JsProof.Test262.OperatorHooks.operand_read
#print axioms JsProof.Test262.OperatorHooks.negation
#print axioms JsProof.Test262.OperatorHooks.Unary.operation
#print axioms JsProof.Test262.OperatorHooks.convert
#print axioms JsProof.Test262.OperatorHooks.run
#print axioms JsProof.Test262.OperatorHooks.Applied
#print axioms JsProof.Test262.OperatorHooks.evaluate
#print axioms JsProof.Test262.OperatorHooks.shift_read
#print axioms JsProof.Test262.OperatorHooks.numeric
#print axioms JsProof.Test262.OperatorHooks.unary_iff
#print axioms JsProof.Test262.OperatorHooks.evaluate_iff
#print axioms JsProof.Test262.OperatorHooks.logical
#print axioms JsProof.Test262.OperatorHooks.shifted
#print axioms JsProof.Test262.OperatorHooks.shift_iff
#print axioms JsProof.Test262.OperatorHooks.Mode.trace
#print axioms JsProof.Test262.OperatorHooks.kept
#print axioms JsProof.Test262.OperatorHooks.abrupt
#print axioms JsProof.Test262.OperatorHooks.Expect
#print axioms JsProof.Test262.OperatorHooks.Expect.holds
#print axioms JsProof.Test262.OperatorHooks.Trial
#print axioms JsProof.Test262.OperatorHooks.Program
#print axioms JsProof.Test262.OperatorHooks.fromTrace
#print axioms JsProof.Test262.OperatorHooks.Completed
#print axioms JsProof.Test262.OperatorHooks.fromTrace_iff
#print axioms JsProof.Test262.OperatorHooks.trace
#print axioms JsProof.Test262.OperatorHooks.Completed.effects
#print axioms JsProof.Test262.OperatorHooks.approved
#print axioms JsProof.Test262.OperatorHooks.Runs
#print axioms JsProof.Test262.OperatorHooks.approved_iff
#print axioms JsProof.Test262.OperatorHooks.Lex.read
#print axioms JsProof.Test262.OperatorHooks.Lex.scan
#print axioms JsProof.Test262.OperatorHooks.Lex.Scanned
#print axioms JsProof.Test262.OperatorHooks.lex
#print axioms JsProof.Test262.OperatorHooks.scanned
#print axioms JsProof.Test262.OperatorHooks.Read.integer
#print axioms JsProof.Test262.OperatorHooks.Read.reply
#print axioms JsProof.Test262.OperatorHooks.Read.callback
#print axioms JsProof.Test262.OperatorHooks.Read.literal
#print axioms JsProof.Test262.OperatorHooks.Read.shift
#print axioms JsProof.Test262.OperatorHooks.Read.unop
#print axioms JsProof.Test262.OperatorHooks.Read.namedShift
#print axioms JsProof.Test262.OperatorHooks.Read.expr
#print axioms JsProof.Test262.OperatorHooks.Read.message
#print axioms JsProof.Test262.OperatorHooks.Read.failure
#print axioms JsProof.Test262.OperatorHooks.Read.catchOpen
#print axioms JsProof.Test262.OperatorHooks.Read.disallow
#print axioms JsProof.Test262.OperatorHooks.Read.caught
#print axioms JsProof.Test262.OperatorHooks.Read.value
#print axioms JsProof.Test262.OperatorHooks.Read.declaration
#print axioms JsProof.Test262.OperatorHooks.Read.trial
#print axioms JsProof.Test262.OperatorHooks.Read.rest
#print axioms JsProof.Test262.OperatorHooks.parse
#print axioms JsProof.Test262.OperatorHooks.Pass
#print axioms JsProof.Test262.OperatorHooks.verified
#print axioms JsProof.Test262.OperatorHooks.Pass.replay
