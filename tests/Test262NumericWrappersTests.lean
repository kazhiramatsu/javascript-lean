import Test262NumericWrappers
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericWrappers.Tests

open JsProof.Values JsProof.Objects





def source (s : String) := ((lex s).toOption.bind parse).map approved
def guardCase := "if (parseFloat(new Number(-1.1)) !== parseFloat('-1.10')) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(new Number(-1.1))));\n}\nif (String(parseFloat(new Number(NaN))) !== 'NaN') {\n throw new Test262Error(\"guard failed: \" + (String(parseFloat(new Number(NaN)))));\n}\nif (parseFloat(new Number(Infinity)) !== Infinity) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(new Number(Infinity))));\n}\nif (parseFloat(new Number(.1e+1)) !== 1) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(new Number(.1e+1))));\n}\nif (parseFloat(-0) !== 0) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n} else {\nif (1 / parseFloat(-0) !== Number.POSITIVE_INFINITY) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n}\n}"
example : source guardCase = some true := by kernel_rfl
def stringCase := "if (String(parseFloat(new String('xx'))) !== 'NaN') {\n throw new Test262Error(\"guard failed: \" + (String(parseFloat(new String('xx')))));\n}\nif (parseFloat(new String('12.00')) !== parseFloat('12')) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(new String('12.00'))));\n}"
example : source stringCase = some true := by kernel_rfl
def assertCase := "assert.sameValue(parseInt(new Number(-1)),parseInt(\"-01\"),\"negative\");\nassert.sameValue(String(parseInt(new Number(Infinity))),\"NaN\",\"special\");\nassert.sameValue(parseInt(-0),0);"
example : source assertCase = some true := by kernel_rfl
def radixCase := "assert.sameValue(parseInt(\"10\",new Number(2)),parseInt(\"10\",2));\nassert.sameValue(parseInt(\"10\",new String(\"2\")),2);\nassert.sameValue(parseInt(\"1\",new Boolean(true)),NaN);\nassert.sameValue(parseFloat(new Boolean(false)),NaN);"
example : source radixCase = some true := by kernel_rfl
def signCase := "if (parseFloat(-0) !== 0) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n} else {\nif (1 / parseFloat(-0) !== Number.POSITIVE_INFINITY) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n}\n}"
example : source signCase = some true := by kernel_rfl
example : source "if (parseFloat(-0) !== 0) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n} else {\nif (1 * parseFloat(-0) !== Number.POSITIVE_INFINITY) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n}\n}" = none := by kernel_rfl
example : source "if (parseFloat(-0) !== 0) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n} else {\nif (1 // parseFloat(-0) !== Number.POSITIVE_INFINITY) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n}\n}" = none := by kernel_rfl
example : source "if (parseFloat(-0) !== 0) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n} else {\nif (1 /*a*/ / parseFloat(-0) !== Number.POSITIVE_INFINITY) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n}\n}" = some true := by kernel_rfl
example : source "if (parseFloat(-0) !== 0) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n} else {\nif (2 / parseFloat(-0) !== Number.POSITIVE_INFINITY) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n}\n}" = none := by kernel_rfl
example : source "if (parseFloat(-0) !== 0) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n} else {\nif (1 / parseFloat(-0) !== Number.NEGATIVE_INFINITY) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n}\n}" = some false := by kernel_rfl
example : source "if (parseFloat(-0) !== 0) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n} else {\nif (1 / parseFloat(+0) !== Number.POSITIVE_INFINITY) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n}\n}" = none := by kernel_rfl
example : source "if (parseFloat(-0) !== 0) {\n throw/*\n*/new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n} else {\nif (1 / parseFloat(-0) !== Number.POSITIVE_INFINITY) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n}\n}" = none := by kernel_rfl
example : source "if (parseFloat(-0) !== 0) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n} else {\nif (1 / parseFloat(-0) !== Number.POSITIVE_INFINITY) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(-0)));\n}\n}alert();" = none := by kernel_rfl
example : source "if (parseFloat(new Number(1.1)) !== 1.1) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(new Number(1.1))));\n}" = none := by kernel_rfl
example : source "if (parseFloat(new Number(-1.1)) !== 1.1) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(new Number(-1.1))));\n}" = some false := by kernel_rfl
example : source "if (parseFloat(new Boolean(false)) !== NaN) {\n throw new Test262Error(\"guard failed: \" + (parseFloat(new Boolean(false))));\n}" = some false := by kernel_rfl
example : source "if (String(parseFloat(new Boolean(false))) !== 'NaN') {\n throw new Test262Error(\"guard failed: \" + (String(parseFloat(new Boolean(false)))));\n}" = some true := by kernel_rfl
example : source "if (String(parseFloat(new Number(1))) !== 'NaN') {\n throw new Test262Error(\"guard failed: \" + (String(parseFloat(new Number(1)))));\n}" = some false := by kernel_rfl
example : source "if (parseFloat('1') !== 1) {\n throw new Test262Error(\"guard failed: \" + (parseFloat('1')));\n}" = none := by kernel_rfl
example : source "assert.sameValue(parseInt(-0), -0);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(1.1), 1);" = none := by kernel_rfl
example : source "assert.sameValue(parseInt('10',new Boolean(false)),10);" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt('10',new Boolean(0)),10);" = none := by kernel_rfl
example : source "assert.sameValue(parseInt('10',new String(2)),2);" = none := by kernel_rfl
example : source "assert.sameValue(parseInt('10',new Number('2')),2);" = none := by kernel_rfl
example : source "assert.sameValue(parseInt('10',new String('3')),3);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(new Number(-1)),-1);" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt('10',new Number(2)),10);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt('10',new Boolean(true)),1);" = some false := by kernel_rfl
example : source "assert.sameValue(parseFloat(new Number(Infinity)),Infinity);" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt('10',new Number(2)),2);Number=0;" = none := by kernel_rfl
example : source "assert.sameValue(parseInt(new Number(1)),1,sideEffect());" = none := by kernel_rfl

def one := allocate BoxedBrand.initial .boolean (.flag true)
def two := allocate one.2 .number (.number (.ofNat 2))
example : one.1 = .object 21 := by kernel_rfl
example : two.1 = .object 22 := by kernel_rfl
example : BoxedBrand.unbox .boolean two.2.extra.slots one.1 = some (.flag true) := by kernel_rfl
example : BoxedBrand.unbox .number two.2.extra.slots one.1 = none := by kernel_rfl
example : BoxedBrand.unbox .number two.2.extra.slots two.1 = some (.number (.ofNat 2)) := by kernel_rfl
example : numberString two.2 one.1 = some .typeError := by kernel_rfl
example : numberString two.2 two.1 = some (.normal (.primitive (.text [50]))) := by kernel_rfl
example : call two.2 (.object 8) two.1 [] = some (.typeError,two.2) := by kernel_rfl
example : call two.2 (.object 9) one.1 [] = some (.normal (.primitive (.flag true)),two.2) := by kernel_rfl
example : NumericPrefix.parseFloat [45,49,46,49] = Decimal.ofRatio true 11 10 := by kernel_rfl
example : NumericPrefix.parseFloat [48] = some .posZero := by kernel_rfl
example : NumericPrefix.parseFloat [45,48] = some .negZero := by kernel_rfl


end JsProof.Test262.NumericWrappers.Tests

#print axioms JsProof.Test262.NumericWrappers.load
#print axioms JsProof.Test262.NumericWrappers.load_ok
#print axioms JsProof.Test262.NumericWrappers.Installed
#print axioms JsProof.Test262.NumericWrappers.initial_install
#print axioms JsProof.Test262.NumericWrappers.wrapper
#print axioms JsProof.Test262.NumericWrappers.allocate
#print axioms JsProof.Test262.NumericWrappers.Argument
#print axioms JsProof.Test262.NumericWrappers.prepare
#print axioms JsProof.Test262.NumericWrappers.Prepared
#print axioms JsProof.Test262.NumericWrappers.prepared_iff
#print axioms JsProof.Test262.NumericWrappers.Fresh
#print axioms JsProof.Test262.NumericWrappers.Prepared.fresh
#print axioms JsProof.Test262.NumericWrappers.Fresh.distinct
#print axioms JsProof.Test262.NumericWrappers.never
#print axioms JsProof.Test262.NumericWrappers.read
#print axioms JsProof.Test262.NumericWrappers.numberString
#print axioms JsProof.Test262.NumericWrappers.Method
#print axioms JsProof.Test262.NumericWrappers.entry
#print axioms JsProof.Test262.NumericWrappers.call
#print axioms JsProof.Test262.NumericWrappers.methods
#print axioms JsProof.Test262.NumericWrappers.codec
#print axioms JsProof.Test262.NumericWrappers.ops
#print axioms JsProof.Test262.NumericWrappers.number_string
#print axioms JsProof.Test262.NumericWrappers.number_inherits
#print axioms JsProof.Test262.NumericWrappers.holds
#print axioms JsProof.Test262.NumericWrappers.number_return
#print axioms JsProof.Test262.NumericWrappers.spelling
#print axioms JsProof.Test262.NumericWrappers.read_clean
#print axioms JsProof.Test262.NumericWrappers.call_clean
#print axioms JsProof.Test262.NumericWrappers.attempted
#print axioms JsProof.Test262.NumericWrappers.finish_clean
#print axioms JsProof.Test262.NumericWrappers.ordinary
#print axioms JsProof.Test262.NumericWrappers.converted
#print axioms JsProof.Test262.NumericWrappers.clean
#print axioms JsProof.Test262.NumericWrappers.preserves
#print axioms JsProof.Test262.NumericWrappers.Call
#print axioms JsProof.Test262.NumericWrappers.Call.rad
#print axioms JsProof.Test262.NumericWrappers.Call.eval
#print axioms JsProof.Test262.NumericWrappers.Called
#print axioms JsProof.Test262.NumericWrappers.called_iff
#print axioms JsProof.Test262.NumericWrappers.Called.unique
#print axioms JsProof.Test262.NumericWrappers.Called.first
#print axioms JsProof.Test262.NumericWrappers.Called.second
#print axioms JsProof.Test262.NumericWrappers.Flavor
#print axioms JsProof.Test262.NumericWrappers.transform
#print axioms JsProof.Test262.NumericWrappers.reciprocal
#print axioms JsProof.Test262.NumericWrappers.only_nan
#print axioms JsProof.Test262.NumericWrappers.Right
#print axioms JsProof.Test262.NumericWrappers.compare
#print axioms JsProof.Test262.NumericWrappers.Right.eval
#print axioms JsProof.Test262.NumericWrappers.Observed
#print axioms JsProof.Test262.NumericWrappers.observed_iff
#print axioms JsProof.Test262.NumericWrappers.Row
#print axioms JsProof.Test262.NumericWrappers.pass
#print axioms JsProof.Test262.NumericWrappers.Passed
#print axioms JsProof.Test262.NumericWrappers.pass_iff
#print axioms JsProof.Test262.NumericWrappers.execute
#print axioms JsProof.Test262.NumericWrappers.Sequence
#print axioms JsProof.Test262.NumericWrappers.execute_iff
#print axioms JsProof.Test262.NumericWrappers.Sequence.unique
#print axioms JsProof.Test262.NumericWrappers.Program
#print axioms JsProof.Test262.NumericWrappers.approved
#print axioms JsProof.Test262.NumericWrappers.Effects
#print axioms JsProof.Test262.NumericWrappers.approved_iff
#print axioms JsProof.Test262.NumericWrappers.Tokens
#print axioms JsProof.Test262.NumericWrappers.Read.division
#print axioms JsProof.Test262.NumericWrappers.Read.scan
#print axioms JsProof.Test262.NumericWrappers.Read.family
#print axioms JsProof.Test262.NumericWrappers.Read.box
#print axioms JsProof.Test262.NumericWrappers.Read.input
#print axioms JsProof.Test262.NumericWrappers.Read.allowedNumber
#print axioms JsProof.Test262.NumericWrappers.Read.allowed
#print axioms JsProof.Test262.NumericWrappers.Read.call
#print axioms JsProof.Test262.NumericWrappers.Read.subject
#print axioms JsProof.Test262.NumericWrappers.Read.right
#print axioms JsProof.Test262.NumericWrappers.Read.failure
#print axioms JsProof.Test262.NumericWrappers.Read.alternate
#print axioms JsProof.Test262.NumericWrappers.Read.branch
#print axioms JsProof.Test262.NumericWrappers.Read.same
#print axioms JsProof.Test262.NumericWrappers.Read.rows
#print axioms JsProof.Test262.NumericWrappers.lex
#print axioms JsProof.Test262.NumericWrappers.parse
#print axioms JsProof.Test262.NumericWrappers.Pass
#print axioms JsProof.Test262.NumericWrappers.verified
#print axioms JsProof.Test262.NumericWrappers.Pass.replay
#print axioms JsProof.Test262.NumericWrappers.Pass.first
