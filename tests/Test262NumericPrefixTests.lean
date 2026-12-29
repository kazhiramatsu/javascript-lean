import Test262NumericPrefix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericPrefix.Tests

open JsProof.Values JsProof.Objects




def source (s : String) : Option Bool :=
  ((lex s).toOption.bind parse).map approved

def decimalCase := "assert.sameValue(parseFloat(\"-.000056e+2_number\"), -0.0056);\nassert.sameValue(parseFloat(\"9.1e-\"),9.1,'rollback');\nassert.sameValue(parseFloat(\"-.nothing\"),NaN);"
example : source decimalCase = some true := by kernel_rfl
def radixCase := "// witness\nassert.sameValue(parseInt(\"   +0XFg\"),parseInt(\"15\",10));\nassert.sameValue(parseInt(\"\\u2006\\t-111x\", 4294967298), -7);\nassert.sameValue(parseInt(\"\\t1\t\", 2.99999), 1);"
example : source radixCase = some true := by kernel_rfl
def signCase := "assert.sameValue(parseInt(\"-00\"),-0);\nassert.sameValue(parseInt(\"+010\", false),10);"
example : source signCase = some true := by kernel_rfl
def primCase := "assert.sameValue(parseFloat(null),NaN);\nassert.sameValue(parseFloat(true),NaN);\nassert.sameValue(parseFloat(\"\\u180E12\"), NaN);"
example : source primCase = some true := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"001_000\"), 1000);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(\"-0\"), 0);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(\"0xCo\",0), 0);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(\"01\",3), 1);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(\"9\",3), 0);" = some false := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"1e9999\"), NaN);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(\"900719925474099100000\"), 9007199254740991000);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(\"111\",2.9999), 3);" = some false := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"1e\"), NaN);" = some false := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"\\u180E1.1\"), 1.1);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(\"1\",true), 1);" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(\"1\",2), parseInt(\"10\",2));" = some false := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"42\",2),42);" = none := by kernel_rfl
example : source "assert.sameValue(parseFloat(1),1);" = none := by kernel_rfl
example : source "assert.sameValue(parseInt(\"111\"),parseFloat(\"111\"));" = none := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"2\"),2.0unexpected);" = none := by kernel_rfl
example : source "assert.sameValue(parseInt(\"1\",02),1);" = none := by kernel_rfl
example : source "assert.sameValue(parseInt(\"1\",2n),1);" = none := by kernel_rfl
example : source "assert.sameValue(parseInt(\"1\",2),1,sideEffect());" = none := by kernel_rfl
example : source "assert.sameValue(parseInt(\"1\",2),1,tag);" = none := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"1\"),1_e2);" = none := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"1\"),+ +1);" = none := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"1\"),++1);" = none := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"1\"),1e);" = none := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"1\"),1;);" = none := by kernel_rfl
example : source "assert.sameValue(parseInt('3'),3);garbage;" = none := by kernel_rfl
example : source "assert.sameValue(parseInt('3'),3);/*" = none := by kernel_rfl
example : source "assert.sameValue(parseFloat('-.000e-7x'),-0,'zero');" = some true := by kernel_rfl
example : source "assert.sameValue(parseFloat('+Infinity?'),Infinity);" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt('11',4294967298),3);" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt('z',3),NaN);" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt('1',-18),NaN);" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt('1',Infinity),1);" = some true := by kernel_rfl
example : source "assert.sameValue(parseFloat('-.5E-2_5'),-0.005);" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt('+0X'),NaN);" = some true := by kernel_rfl

def sample : Text := [45,50,101,43,33]

example : Longest sample sample.length (some (.decimal true 2 0)) :=
  longest_iff.mp (by kernel_rfl)
example : parseInt literal [90,122,33] (.ofNat 36) = some (.ofNat 1295) := by kernel_rfl
example : parseInt reject [90,122,33] (.ofNat 36) = none := by kernel_rfl
example : parseInt reject [57,57] (.ofNat 8) = some .nan := by kernel_rfl
example : parseInt reject [45,48,88,48] .nan = some .negZero := by kernel_rfl
example : parseInt reject [48,120,70,70] (.ofNat 10) = some .posZero := by kernel_rfl
example : run flat reject .integer empty (.symbol 8) (.object 0) = some (.typeError,empty) :=
  by kernel_rfl
example : run flat reject .floating empty (.primitive (.text [50])) (.symbol 0) =
    some (.normal (.ofNat 2),empty) := by kernel_rfl
example : run flat reject .integer empty (.primitive (.text [50])) (.symbol 0) =
    some (.typeError,empty) := by kernel_rfl

example : source "assert.sameValue(parseInt('009',Number.POSITIVE_INFINITY),9);" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt('010',Number.NEGATIVE_INFINITY),10);" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt('009',Number.NEGATIVE_INFINITYx),9);" = none := by kernel_rfl


end JsProof.Test262.NumericPrefix.Tests

#print axioms JsProof.Test262.NumericPrefix.longest
#print axioms JsProof.Test262.NumericPrefix.Longest
#print axioms JsProof.Test262.NumericPrefix.zero
#print axioms JsProof.Test262.NumericPrefix.maximal
#print axioms JsProof.Test262.NumericPrefix.longest_unique
#print axioms JsProof.Test262.NumericPrefix.longest_iff
#print axioms JsProof.Test262.NumericPrefix.parseFloat
#print axioms JsProof.Test262.NumericPrefix.Floating
#print axioms JsProof.Test262.NumericPrefix.parseFloat_iff
#print axioms JsProof.Test262.NumericPrefix.no_literal
#print axioms JsProof.Test262.NumericPrefix.unrounded
#print axioms JsProof.Test262.NumericPrefix.digit36
#print axioms JsProof.Test262.NumericPrefix.digit36_lt
#print axioms JsProof.Test262.NumericPrefix.digits
#print axioms JsProof.Test262.NumericPrefix.Reads
#print axioms JsProof.Test262.NumericPrefix.reads_digits
#print axioms JsProof.Test262.NumericPrefix.Reads.eq
#print axioms JsProof.Test262.NumericPrefix.digits_iff
#print axioms JsProof.Test262.NumericPrefix.Magnitude
#print axioms JsProof.Test262.NumericPrefix.Reads.exact
#print axioms JsProof.Test262.NumericPrefix.Reads.stopped
#print axioms JsProof.Test262.NumericPrefix.Reads.maximal
#print axioms JsProof.Test262.NumericPrefix.choose
#print axioms JsProof.Test262.NumericPrefix.invalid_base
#print axioms JsProof.Test262.NumericPrefix.default_base
#print axioms JsProof.Test262.NumericPrefix.explicit_base
#print axioms JsProof.Test262.NumericPrefix.Policy
#print axioms JsProof.Test262.NumericPrefix.reject
#print axioms JsProof.Test262.NumericPrefix.literal
#print axioms JsProof.Test262.NumericPrefix.prescribed
#print axioms JsProof.Test262.NumericPrefix.select
#print axioms JsProof.Test262.NumericPrefix.select_reject
#print axioms JsProof.Test262.NumericPrefix.select_exact
#print axioms JsProof.Test262.NumericPrefix.select_option
#print axioms JsProof.Test262.NumericPrefix.numeric
#print axioms JsProof.Test262.NumericPrefix.Numeric
#print axioms JsProof.Test262.NumericPrefix.numeric_iff
#print axioms JsProof.Test262.NumericPrefix.parseInt
#print axioms JsProof.Test262.NumericPrefix.Integer
#print axioms JsProof.Test262.NumericPrefix.parseInt_iff
#print axioms JsProof.Test262.NumericPrefix.Numeric.prescribed_value
#print axioms JsProof.Test262.NumericPrefix.Numeric.every
#print axioms JsProof.Test262.NumericPrefix.no_approximation
#print axioms JsProof.Test262.NumericPrefix.V
#print axioms JsProof.Test262.NumericPrefix.Op
#print axioms JsProof.Test262.NumericPrefix.Op.name
#print axioms JsProof.Test262.NumericPrefix.resumeRead
#print axioms JsProof.Test262.NumericPrefix.run
#print axioms JsProof.Test262.NumericPrefix.Stringified
#print axioms JsProof.Test262.NumericPrefix.CoercedRadix
#print axioms JsProof.Test262.NumericPrefix.ReadNumber
#print axioms JsProof.Test262.NumericPrefix.Invoked
#print axioms JsProof.Test262.NumericPrefix.resume_iff
#print axioms JsProof.Test262.NumericPrefix.invoked_iff
#print axioms JsProof.Test262.NumericPrefix.Invoked.unique
#print axioms JsProof.Test262.NumericPrefix.Invoked.every
#print axioms JsProof.Test262.NumericPrefix.thrown
#print axioms JsProof.Test262.NumericPrefix.normalized
#print axioms JsProof.Test262.NumericPrefix.codec
#print axioms JsProof.Test262.NumericPrefix.flat
#print axioms JsProof.Test262.NumericPrefix.empty
#print axioms JsProof.Test262.NumericPrefix.Call
#print axioms JsProof.Test262.NumericPrefix.Call.r
#print axioms JsProof.Test262.NumericPrefix.Call.eval
#print axioms JsProof.Test262.NumericPrefix.Call.Effect
#print axioms JsProof.Test262.NumericPrefix.Call.eval_iff
#print axioms JsProof.Test262.NumericPrefix.Expected
#print axioms JsProof.Test262.NumericPrefix.Expected.eval
#print axioms JsProof.Test262.NumericPrefix.Expected.Effect
#print axioms JsProof.Test262.NumericPrefix.Expected.eval_iff
#print axioms JsProof.Test262.NumericPrefix.Probe
#print axioms JsProof.Test262.NumericPrefix.Probe.check
#print axioms JsProof.Test262.NumericPrefix.Probe.Effect
#print axioms JsProof.Test262.NumericPrefix.Probe.checked
#print axioms JsProof.Test262.NumericPrefix.Probe.every
#print axioms JsProof.Test262.NumericPrefix.Program
#print axioms JsProof.Test262.NumericPrefix.checked
#print axioms JsProof.Test262.NumericPrefix.Effects
#print axioms JsProof.Test262.NumericPrefix.checked_iff
#print axioms JsProof.Test262.NumericPrefix.universal_iff
#print axioms JsProof.Test262.NumericPrefix.Item
#print axioms JsProof.Test262.NumericPrefix.Tokens
#print axioms JsProof.Test262.NumericPrefix.Read.Parser
#print axioms JsProof.Test262.NumericPrefix.Read.numericStart
#print axioms JsProof.Test262.NumericPrefix.Read.runChars
#print axioms JsProof.Test262.NumericPrefix.Read.numeral
#print axioms JsProof.Test262.NumericPrefix.Read.number
#print axioms JsProof.Test262.NumericPrefix.Read.scan
#print axioms JsProof.Test262.NumericPrefix.lex
#print axioms JsProof.Test262.NumericPrefix.Read.op
#print axioms JsProof.Test262.NumericPrefix.Read.textInput
#print axioms JsProof.Test262.NumericPrefix.Read.unsigned
#print axioms JsProof.Test262.NumericPrefix.Read.numeric
#print axioms JsProof.Test262.NumericPrefix.Read.argument
#print axioms JsProof.Test262.NumericPrefix.Read.afterInput
#print axioms JsProof.Test262.NumericPrefix.Read.invoke
#print axioms JsProof.Test262.NumericPrefix.Read.expected
#print axioms JsProof.Test262.NumericPrefix.Read.finish
#print axioms JsProof.Test262.NumericPrefix.Read.row
#print axioms JsProof.Test262.NumericPrefix.Read.rows
#print axioms JsProof.Test262.NumericPrefix.parse
#print axioms JsProof.Test262.NumericPrefix.approved
#print axioms JsProof.Test262.NumericPrefix.Pass
#print axioms JsProof.Test262.NumericPrefix.verified
#print axioms JsProof.Test262.NumericPrefix.Pass.replay
#print axioms JsProof.Test262.NumericPrefix.Pass.answers
