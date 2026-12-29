import Test262NumericHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericHooks.Tests

open JsProof.Values JsProof.Objects





def source (s : String) := ((lex s).toOption.bind parse).map approved

def floatCase := "var object = {valueOf:function() {return 2;}, toString:function() {return {};}}\nif (parseFloat(object) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }"
example : source floatCase = some true := by kernel_rfl
def intCase := "var object = {valueOf:function() {return 0;}, toString:function() {return {};}};\nassert.sameValue(parseInt(object), 0, \"synthetic int input or continuation failed, observed value: \");"
example : source intCase = some true := by kernel_rfl
def baseCase := "var object = {valueOf:function() {return {};}, toString:function() {return 2;}};\nassert.sameValue(parseInt(\"11\", object), parseInt(\"11\", 2), \"synthetic base input or continuation failed, observed value: \");"
example : source baseCase = some true := by kernel_rfl
def unusualCase := "var object = {valueOf:function() {return 1;}};\nassert.sameValue(parseFloat(object), NaN, \"synthetic float input or continuation failed, observed value: \");"
example : source unusualCase = some true := by kernel_rfl
def guardCase := "try { var object = {valueOf:function() {throw \"unexpected\";}, toString:function() {return 1;}};\nif (parseFloat(object) !== 1) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); } } catch (e) { if (e === \"unexpected\") { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \"); } else { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (e)); } }"
example : source guardCase = some true := by kernel_rfl
def recoveredCase := "try { var object = {valueOf:function() {return 2;}, toString:function() {throw \"unexpected\";}};\nassert.sameValue(parseInt(\"11\", object), parseInt(\"11\", 2), \"synthetic base input or continuation failed, observed value: \"); } catch (e) { assert.notSameValue(e, \"unexpected\", \"synthetic base input or continuation failed, observed value: \"); }"
example : source recoveredCase = some true := by kernel_rfl
def errFloatCase := "try { var object = {valueOf:function() {return 2;}, toString:function() {throw \"boom\";}};\nparseFloat(object); throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); } catch (e) { if (e !== \"boom\") { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (e)); } }"
example : source errFloatCase = some true := by kernel_rfl
def errIntCase := "try { var object = {toString:function() {throw \"boom\";}};\nparseInt(object); Test262Error.thrower(\"synthetic int input or continuation failed, observed value: \" + (parseInt(object))); } catch (e) { assert.sameValue(e, \"boom\", \"synthetic int input or continuation failed, observed value: \"); }"
example : source errIntCase = some true := by kernel_rfl
def invalidFloatCase := "try { var object = {toString:function() {return {};}};\nparseFloat(object); throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); } catch (e) { if ((e instanceof TypeError) !== true) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (e)); } }"
example : source invalidFloatCase = some true := by kernel_rfl
def invalidIntCase := "try { var object = {valueOf:function() {return {};}, toString:function() {return {};}};\nparseInt(\"11\", object); Test262Error.thrower(\"synthetic base input or continuation failed, observed value: \" + (parseInt(\"11\", object))); } catch (e) { assert.sameValue(e instanceof TypeError, true, \"synthetic base input or continuation failed, observed value: \"); }"
example : source invalidIntCase = some true := by kernel_rfl
example : source "var object = {valueOf:function() {return 2;}, toString:function() {return 1;}}\nif (parseFloat(object) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = some false := by kernel_rfl
example : source "var object = {valueOf:function() {return 2;}, toString:function() {throw \"override\";}}\nif (parseFloat(object) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = some false := by kernel_rfl
example : source "var object = {valueOf:function() {return\n2;}, toString:function() {return {};}}\nif (parseFloat(object) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = none := by kernel_rfl
example : source "var object = {valueOf:function() {return /*\n*/2;}, toString:function() {return {};}}\nif (parseFloat(object) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = none := by kernel_rfl
example : source "var object = {valueOf:function() {return /*ok*/2;}, toString:function() {return {};}}\nif (parseFloat(object) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = some true := by kernel_rfl
example : source "var object = {valueOf:function() {return 3;}, toString:function() {return {};}}\nif (parseFloat(object) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = none := by kernel_rfl
example : source "var object = {toString:function() {return 2;}, toString:function() {return {};}}\nif (parseFloat(object) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = none := by kernel_rfl
example : source "var object = {valueOf:function() {return 2;}, toString:function() {return {};}} if (parseFloat(object) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = none := by kernel_rfl
example : source "var object = {valueOf:function() {return 2;}, toString:function() {return {};}}\nif (parseFloat(object) != 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = none := by kernel_rfl
example : source "var object = {valueOf:function() {return 2;}, toString:function() {return {};}}\nif (parseFloat(object) === 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = none := by kernel_rfl
example : source "var object = {valueOf:function() {return 2;}, toString:function() {return {};}}\nif (parseFloat(x) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = none := by kernel_rfl
example : source "var object = {valueOf:function() {return 2;}, toString:function() {return {};}}\nif (parseFloat(object) !== 2) { throw new Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }" = none := by kernel_rfl
example : source "var object = {valueOf:function() {return 0;}, toString:function() {return {};}};\nassert.sameValue(parseInt(object), 1, \"synthetic int input or continuation failed, observed value: \");" = some false := by kernel_rfl
example : source "var object = {valueOf:function() {return {};}, toString:function() {return 2;}};\nassert.sameValue(parseInt(\"11\", object), parseInt(\"11\", 1), \"synthetic base input or continuation failed, observed value: \");" = some false := by kernel_rfl
example : source "var object = {valueOf:function() {return {};}, toString:function() {return 2;}};\nassert.sameValue(parseInt(\"11\", object), parseInt(\"12\", 2), \"synthetic base input or continuation failed, observed value: \");" = none := by kernel_rfl
example : source "var object = {valueOf:function() {return 1;}};\nassert.sameValue(parseFloat(object), 1, \"synthetic float input or continuation failed, observed value: \");" = some false := by kernel_rfl
example : source "try { var object = {valueOf:function() {throw \"unexpected\";}, toString:function() {return {};}};\nif (parseFloat(object) !== 1) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); } } catch (e) { if (e === \"unexpected\") { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \"); } else { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (e)); } }" = some false := by kernel_rfl
example : source "try { var object = {valueOf:function() {return {};}, toString:function() {throw \"unexpected\";}};\nassert.sameValue(parseInt(\"11\", object), parseInt(\"11\", 2), \"synthetic base input or continuation failed, observed value: \"); } catch (e) { assert.notSameValue(e, \"unexpected\", \"synthetic base input or continuation failed, observed value: \"); }" = some false := by kernel_rfl
example : source "try { var object = {valueOf:function() {return 2;}, toString:function() {throw \"unexpected\";}};\nassert.sameValue(parseInt(\"11\", object), parseInt(\"11\", 2), \"synthetic base input or continuation failed, observed value: \"); } catch (e) { assert.sameValue(e, \"unexpected\", \"synthetic base input or continuation failed, observed value: \"); }" = none := by kernel_rfl
example : source "try { var object = {valueOf:function() {throw \"unrelated\";}, toString:function() {throw \"unexpected\";}};\nassert.sameValue(parseInt(\"11\", object), parseInt(\"11\", 2), \"synthetic base input or continuation failed, observed value: \"); } catch (e) { assert.notSameValue(e, \"unexpected\", \"synthetic base input or continuation failed, observed value: \"); }" = some false := by kernel_rfl
example : source "try { var object = {valueOf:function() {return 2;}, toString:function() {throw\n\"boom\";}};\nparseFloat(object); throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); } catch (e) { if (e !== \"boom\") { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (e)); } }" = none := by kernel_rfl
example : source "try { var object = {valueOf:function() {return 2;}, toString:function() {throw \"boom\";}};\nparseFloat(object); throw/*\n*/new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); } catch (e) { if (e !== \"boom\") { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (e)); } }" = none := by kernel_rfl
example : source "try { var object = {valueOf:function() {return 2;}, toString:function() {throw \"boom\";}};\nparseFloat(object); throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); } catch (e) { if (e === \"boom\") { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (e)); } }" = none := by kernel_rfl
example : source "try { var object = {valueOf:function() {return 2;}, toString:function() {throw \"boom\";}};\nparseFloat(object); throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); } catch (e) { if (e !== \"different\") { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (e)); } }" = some false := by kernel_rfl
example : source "try { var object = {toString:function() {throw \"boom\";}};\nparseInt(object); Test262Error.throws(\"synthetic int input or continuation failed, observed value: \" + (parseInt(object))); } catch (e) { assert.sameValue(e, \"boom\", \"synthetic int input or continuation failed, observed value: \"); }" = none := by kernel_rfl
example : source "try { var object = {toString:function() {return 2;}};\nparseInt(object); Test262Error.thrower(\"synthetic int input or continuation failed, observed value: \" + (parseInt(object))); } catch (e) { assert.sameValue(e, \"boom\", \"synthetic int input or continuation failed, observed value: \"); }" = some false := by kernel_rfl
example : source "try { var object = {valueOf:function() {return {};}, toString:function() {return {};}};\nparseInt(\"11\", object); Test262Error.thrower(\"synthetic base input or continuation failed, observed value: \" + (parseInt(\"11\", object))); } catch (e) { assert.sameValue(e instanceof Error, true, \"synthetic base input or continuation failed, observed value: \"); }" = none := by kernel_rfl
example : source "try { var object = {valueOf:function() {return {};}, toString:function() {return {};}};\nparseInt(\"11\", object); Test262Error.thrower(\"synthetic base input or continuation failed, observed value: \" + (parseInt(\"11\", object))); } catch (e) { assert.sameValue(e instanceof TypeError, false, \"synthetic base input or continuation failed, observed value: \"); }" = none := by kernel_rfl
example : source "try { var object = {toString:function() {return {};}};\nparseFloat(object); throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); } catch (e) { if ((e instanceof TypeError) !== false) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (e)); } }" = none := by kernel_rfl
example : source "try { var object = {toString:function() {return 1;}};\nparseFloat(object); throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); } catch (e) { if ((e instanceof TypeError) !== true) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (e)); } }" = some false := by kernel_rfl
example : source "var object = {valueOf:function() {return 2;}, toString:function() {return {};}}\nif (parseFloat(object) !== 2) { throw new Test262Error(\"synthetic float input or continuation failed, observed value: \" + (parseFloat(object))); }var object;" = none := by kernel_rfl
example : source "var object = {valueOf:function() {return 0;}, toString:function() {return {};}};\nassert.sameValue(parseInt(object), 0, \"synthetic int input or continuation failed, observed value: \");alert();" = none := by kernel_rfl

def both := ArrayPrimitive.Methods.mk (some .object) (some .object)
example : order both .string = [.string,.number] := by kernel_rfl
example : order both .number = [.number,.string] := by kernel_rfl
example : order ⟨some (.fail [7]),some .object⟩ .number = [.number] := by kernel_rfl
example : order ⟨none,some .object⟩ .number = [.inheritedNumber,.string] := by kernel_rfl
example : order ⟨some .object,none⟩ .string = [.inheritedString] := by kernel_rfl


end JsProof.Test262.NumericHooks.Tests

#print axioms JsProof.Test262.NumericHooks.valueCall
#print axioms JsProof.Test262.NumericHooks.textCall
#print axioms JsProof.Test262.NumericHooks.order
#print axioms JsProof.Test262.NumericHooks.operations
#print axioms JsProof.Test262.NumericHooks.effects
#print axioms JsProof.Test262.NumericHooks.dispatch
#print axioms JsProof.Test262.NumericHooks.conversion_trace
#print axioms JsProof.Test262.NumericHooks.recorded
#print axioms JsProof.Test262.NumericHooks.Use
#print axioms JsProof.Test262.NumericHooks.Use.op
#print axioms JsProof.Test262.NumericHooks.Use.input
#print axioms JsProof.Test262.NumericHooks.Use.base
#print axioms JsProof.Test262.NumericHooks.Use.hint
#print axioms JsProof.Test262.NumericHooks.Entered
#print axioms JsProof.Test262.NumericHooks.from_text
#print axioms JsProof.Test262.NumericHooks.from_radix
#print axioms JsProof.Test262.NumericHooks.order_exact
#print axioms JsProof.Test262.NumericHooks.Claim
#print axioms JsProof.Test262.NumericHooks.Trial
#print axioms JsProof.Test262.NumericHooks.comparison
#print axioms JsProof.Test262.NumericHooks.answer
#print axioms JsProof.Test262.NumericHooks.Holds
#print axioms JsProof.Test262.NumericHooks.answer_iff
#print axioms JsProof.Test262.NumericHooks.attempt
#print axioms JsProof.Test262.NumericHooks.accepts
#print axioms JsProof.Test262.NumericHooks.Finished
#print axioms JsProof.Test262.NumericHooks.accepts_iff
#print axioms JsProof.Test262.NumericHooks.Finished.threw
#print axioms JsProof.Test262.NumericHooks.Finished.typeError
#print axioms JsProof.Test262.NumericHooks.Program
#print axioms JsProof.Test262.NumericHooks.approved
#print axioms JsProof.Test262.NumericHooks.Effects
#print axioms JsProof.Test262.NumericHooks.approved_iff
#print axioms JsProof.Test262.NumericHooks.Read.Parser
#print axioms JsProof.Test262.NumericHooks.Read.Terms
#print axioms JsProof.Test262.NumericHooks.Read.same
#print axioms JsProof.Test262.NumericHooks.Read.caught
#print axioms JsProof.Test262.NumericHooks.Read.call
#print axioms JsProof.Test262.NumericHooks.Read.number
#print axioms JsProof.Test262.NumericHooks.Read.expression
#print axioms JsProof.Test262.NumericHooks.Read.hook
#print axioms JsProof.Test262.NumericHooks.Read.methods
#print axioms JsProof.Test262.NumericHooks.Read.declare
#print axioms JsProof.Test262.NumericHooks.Read.select
#print axioms JsProof.Test262.NumericHooks.Read.normal
#print axioms JsProof.Test262.NumericHooks.Read.normalCatch
#print axioms JsProof.Test262.NumericHooks.Read.floatError
#print axioms JsProof.Test262.NumericHooks.Read.intError
#print axioms JsProof.Test262.NumericHooks.Read.abrupt
#print axioms JsProof.Test262.NumericHooks.Read.trial
#print axioms JsProof.Test262.NumericHooks.Read.rest
#print axioms JsProof.Test262.NumericHooks.lex
#print axioms JsProof.Test262.NumericHooks.parse
#print axioms JsProof.Test262.NumericHooks.Pass
#print axioms JsProof.Test262.NumericHooks.verified
#print axioms JsProof.Test262.NumericHooks.Pass.replay
#print axioms JsProof.Test262.NumericHooks.Pass.traces
