import Test262LineBreaks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LineBreaks.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "///*" = some true := by kernel_rfl
example : inspect "/**/ /*/*/ // */" = some true := by kernel_rfl
example : inspect "/*unterminated" = none := by kernel_rfl
example : inspect "/*a*/ 1;" = none := by kernel_rfl
example : inspect "/*comment*/ eval('x')" = none := by kernel_rfl
example : inspect "'l'/* line */'r'" = none := by kernel_rfl
example : inspect "'l'/*\\u2028*/'r'" = none := by kernel_rfl
example : inspect "'a\\n'/**/'b'" = none := by kernel_rfl
example : inspect "assert.sameValue(33,//᠎99\n33);" = some true := by kernel_rfl
example : inspect "assert.sameValue(0,/*᠎*/2);" = some false := by kernel_rfl
example : inspect "var prop='X\\u2028';assert.sameValue(prop.length,2);assert.sameValue(prop[1],'\\u2028');assert.notSameValue(prop,'X');" = some true := by kernel_rfl
example : inspect "var prop='X\\u2028';assert.sameValue(prop.length,1);assert.sameValue(prop[1],'\\u2028');assert.notSameValue(prop,'X');" = some false := by kernel_rfl
example : inspect "var prop='X\\u2028';assert.sameValue(prop.length,2);assert.sameValue(prop[2],'\\u2028');assert.notSameValue(prop,'X');" = some false := by kernel_rfl
example : inspect "var prop='X\\u2028';assert.sameValue(prop.length,2);assert.sameValue(prop[1],'\\u2028');assert.sameValue(prop,'X');" = some false := by kernel_rfl
example : inspect "var prop='X\\ud801';assert.sameValue(prop.length,2);assert.sameValue(prop[1],'\\u2028');assert.notSameValue(prop,'X');" = some false := by kernel_rfl
example : inspect "'l'/*\r*/'r'" = some true := by kernel_rfl
example : inspect "'l'/*\n*/'r'" = some true := by kernel_rfl
example : inspect "'l'/* */'r'" = some true := by kernel_rfl
example : inspect "'l'/* */'r'" = some true := by kernel_rfl
example : inspect "'l'/*\r\n*/'r'" = some true := by kernel_rfl

end JsProof.Test262.LineBreaks.Tests

#print axioms JsProof.Test262.LineBreaks.Check
#print axioms JsProof.Test262.LineBreaks.Check.valid
#print axioms JsProof.Test262.LineBreaks.Check.Observed
#print axioms JsProof.Test262.LineBreaks.Check.seen
#print axioms JsProof.Test262.LineBreaks.prototype_boundary
#print axioms JsProof.Test262.LineBreaks.property
#print axioms JsProof.Test262.LineBreaks.Projected
#print axioms JsProof.Test262.LineBreaks.projected
#print axioms JsProof.Test262.LineBreaks.Program
#print axioms JsProof.Test262.LineBreaks.approved
#print axioms JsProof.Test262.LineBreaks.raw
#print axioms JsProof.Test262.LineBreaks.endSlot
#print axioms JsProof.Test262.LineBreaks.scriptResult
#print axioms JsProof.Test262.LineBreaks.empty
#print axioms JsProof.Test262.LineBreaks.inserted
#print axioms JsProof.Test262.LineBreaks.Observed
#print axioms JsProof.Test262.LineBreaks.evaluated
#print axioms JsProof.Test262.LineBreaks.lex
#print axioms JsProof.Test262.LineBreaks.check
#print axioms JsProof.Test262.LineBreaks.projection
#print axioms JsProof.Test262.LineBreaks.numbers
#print axioms JsProof.Test262.LineBreaks.parse
#print axioms JsProof.Test262.LineBreaks.asi
#print axioms JsProof.Test262.LineBreaks.Pass
#print axioms JsProof.Test262.LineBreaks.verified
#print axioms JsProof.Test262.LineBreaks.Pass.replay
