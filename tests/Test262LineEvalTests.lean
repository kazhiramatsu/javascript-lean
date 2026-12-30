import Test262LineEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LineEval.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : retained true (Directive.number 0) (Directive.number 91) = Directive.number 0 ∧
    retained false (Directive.number 0) (Directive.number 91) = Directive.number 91 := ⟨rfl,rfl⟩
example : inspect "assert.sameValue(eval(\"7 //\\u180Evalue\"),7);" = some true := by kernel_rfl
example : inspect "assert.sameValue(eval(\"7 //\\u180Evalue\"),6);" = some false := by kernel_rfl
example : inspect "assert.sameValue(eval(\"7 //\\u2028value\"),7);" = some false := by kernel_rfl
example : inspect "assert.sameValue(eval(\"7 /*\\u180Evalue\"),7);" = some false := by kernel_rfl
example : inspect "var y=9;var z=5;var\rx\r=\ry\r+\rz\r;if(x !== 14){throw new Test262Error('bad'+(x));}x=0;\nvar y=11;var z=4;var\rx\r=\ry\r-\rz\r;if(x !== 7){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=3;var z=5;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028*\\u2028z\\u2028;result = x;\");if(result !== 15){throw new Test262Error('bad'+(result));}\nresult=0;\nvar y=24;var z=4;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029/\\u2029z\\u2029;result = x;\");if(result !== 6){throw new Test262Error('bad'+(result));}" = some true := by kernel_rfl
example : inspect "var y=13;var z=4;var\rx\r=\ry\r%\rz\r;if(x !== 1){throw new Test262Error('bad'+(x));}x=0;\nvar y=3;var z=2;var\rx\r=\ry\r<<\rz\r;if(x !== 12){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=0;var z=8;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029<\\u2029z\\u2029;result = x;\");if(result !== true){throw new Test262Error('bad'+(result));}\nresult=0;\nvar y=30;var z=2;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028>>\\u2028z\\u2028;result = x;\");if(result !== 7){throw new Test262Error('bad'+(result));}" = some true := by kernel_rfl
example : inspect "var y=9;var z=5;var\rx\r=\ry\r+\rz\r;if(x !== 15){throw new Test262Error('bad'+(x));}x=0;\nvar y=11;var z=4;var\rx\r=\ry\r-\rz\r;if(x !== 7){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=3;var z=5;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028*\\u2028z\\u2028;result = x;\");if(result !== 15){throw new Test262Error('bad'+(result));}\nresult=0;\nvar y=24;var z=4;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029/\\u2029z\\u2029;result = x;\");if(result !== 6){throw new Test262Error('bad'+(result));}" = some false := by kernel_rfl
example : inspect "var y=9;var z=5;var\rx\r=\ry\r+\rz\r;if(x !== 14){throw new Test262Error('bad'+(x));}x=0;\nvar y=11;var z=4;var\rx\r=\ry\r-\rz\r;if(x !== 7){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=3;var z=5;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028*\\u2028z\\u2028;result = x;\");if(result !== 14){throw new Test262Error('bad'+(result));}\nresult=0;\nvar y=24;var z=4;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029/\\u2029z\\u2029;result = x;\");if(result !== 6){throw new Test262Error('bad'+(result));}" = some false := by kernel_rfl
example : inspect "var y=9;var z=5;var\rx\r=\ry\r+\rz\r;if(x !== 14){throw\nnew Test262Error('bad'+(x));}x=0;\nvar y=11;var z=4;var\rx\r=\ry\r-\rz\r;if(x !== 7){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=3;var z=5;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028*\\u2028z\\u2028;result = x;\");if(result !== 15){throw new Test262Error('bad'+(result));}\nresult=0;\nvar y=24;var z=4;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029/\\u2029z\\u2029;result = x;\");if(result !== 6){throw new Test262Error('bad'+(result));}" = none := by kernel_rfl
example : inspect "var y=13;var z=4;var\rx\r=\ry\r%\rz\r;if(x !== 1){throw new Test262Error('bad'+(x));}x=0;\nvar y=3;var z=2;var\rx\r=\ry\r< <\rz\r;if(x !== 12){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=0;var z=8;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029<\\u2029z\\u2029;result = x;\");if(result !== true){throw new Test262Error('bad'+(result));}\nresult=0;\nvar y=30;var z=2;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028>>\\u2028z\\u2028;result = x;\");if(result !== 7){throw new Test262Error('bad'+(result));}" = none := by kernel_rfl
example : inspect "var y=9;var z=5;var\rx\r=\ry\r+\rz\r;if(x !== 14){throw new Test262Error('bad'+(x));}x=0;\nvar y=11;var z=4;var\rx\r=\ry\r-\rz\r;if(x !== 7){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=3;var z=5;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028*\\u2028z\\u2028;result = x;\");if(result !== 15){throw new Test262Error('bad'+(result));}\nx=0;\nvar y=24;var z=4;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029/\\u2029z\\u2029;result = x;\");if(result !== 6){throw new Test262Error('bad'+(result));}" = none := by kernel_rfl
example : inspect "var y=9;var z=5;var\rx\r=\ry\r+\rz\r;if(x !== 14){throw new Test262Error('bad'+(x));}x=0;\nvar y=11;var z=4;var\rx\r=\ry\r-\rz\r;if(x !== 7){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=3;var z=5;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028*\\u2028z\\u2028;result = y;\");if(result !== 15){throw new Test262Error('bad'+(result));}\nresult=0;\nvar y=24;var z=4;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029/\\u2029z\\u2029;result = x;\");if(result !== 6){throw new Test262Error('bad'+(result));}" = some false := by kernel_rfl
example : inspect "var y=9;var z=5;var\rx\r=\ry\r+\rz\r;if(x !== 14){throw new Test262Error('bad'+(x));}x=0;\nvar y=11;var z=4;var\rx\r=\ry\r-\rz\r;if(x !== 7){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=3;var z=5;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028*\\u2028z\\u2028;result = x;x++;\");if(result !== 15){throw new Test262Error('bad'+(result));}\nresult=0;\nvar y=24;var z=4;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029/\\u2029z\\u2029;result = x;\");if(result !== 6){throw new Test262Error('bad'+(result));}" = some false := by kernel_rfl
example : inspect "var y=13;var z=4;var\rx\r=\ry\r%\rz\r;if(x !== 1){throw new Test262Error('bad'+(x));}x=0;\nvar y=3;var z=2;var\rx\r=\ry\r<<\rz\r;if(x !== 12){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=0;var z=8;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029<\\u2029z\\u2029;result = x;\");if(result !== 1){throw new Test262Error('bad'+(result));}\nresult=0;\nvar y=30;var z=2;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028>>\\u2028z\\u2028;result = x;\");if(result !== 7){throw new Test262Error('bad'+(result));}" = some false := by kernel_rfl
example : inspect "var y=9;var z=5;var\rx\r=\ry\r+\rz\r;if(x !== 14){throw new Test262Error('bad'+(x));}x=0;\nvar y=11;var z=4;var\rx\r=\ry\r-\rz\r;if(x !== 7){throw new Test262Error('bad'+(x));}x=0;\nvar result;\nvar y=3;var z=5;eval(\"var\\u2028x\\u2028=\\u2028y\\u2028*\\u2028z\\u2028;result = x;\");if(result !== 15){throw new Test262Error('bad'+(result));}\nresult=0;\nvar y=24;var z=4;eval(\"var\\u2029x\\u2029=\\u2029y\\u2029/\\u2029z\\u2029;result = x;\");if(result !== 6){throw new Test262Error('bad'+(result));};" = none := by kernel_rfl

end JsProof.Test262.LineEval.Tests

#print axioms JsProof.Test262.LineEval.part
#print axioms JsProof.Test262.LineEval.scan
#print axioms JsProof.Test262.LineEval.Scanned
#print axioms JsProof.Test262.LineEval.sound
#print axioms JsProof.Test262.LineEval.Scanned.deterministic
#print axioms JsProof.Test262.LineEval.tokenize
#print axioms JsProof.Test262.LineEval.lex
#print axioms JsProof.Test262.LineEval.scanned
#print axioms JsProof.Test262.LineEval.nested
#print axioms JsProof.Test262.LineEval.inside
#print axioms JsProof.Test262.LineEval.Op
#print axioms JsProof.Test262.LineEval.Op.tag
#print axioms JsProof.Test262.LineEval.Op.apply
#print axioms JsProof.Test262.LineEval.operator
#print axioms JsProof.Test262.LineEval.computation
#print axioms JsProof.Test262.LineEval.Body
#print axioms JsProof.Test262.LineEval.body
#print axioms JsProof.Test262.LineEval.decode
#print axioms JsProof.Test262.LineEval.decoded
#print axioms JsProof.Test262.LineEval.global
#print axioms JsProof.Test262.LineEval.empty
#print axioms JsProof.Test262.LineEval.declarations
#print axioms JsProof.Test262.LineEval.initialized
#print axioms JsProof.Test262.LineEval.enter
#print axioms JsProof.Test262.LineEval.run
#print axioms JsProof.Test262.LineEval.engine
#print axioms JsProof.Test262.LineEval.retained
#print axioms JsProof.Test262.LineEval.scope
#print axioms JsProof.Test262.LineEval.publish
#print axioms JsProof.Test262.LineEval.performed
#print axioms JsProof.Test262.LineEval.Clause
#print axioms JsProof.Test262.LineEval.Outer
#print axioms JsProof.Test262.LineEval.Inner
#print axioms JsProof.Test262.LineEval.Program
#print axioms JsProof.Test262.LineEval.inputs
#print axioms JsProof.Test262.LineEval.prepare
#print axioms JsProof.Test262.LineEval.agrees
#print axioms JsProof.Test262.LineEval.inner
#print axioms JsProof.Test262.LineEval.literal
#print axioms JsProof.Test262.LineEval.approved
#print axioms JsProof.Test262.LineEval.Matches
#print axioms JsProof.Test262.LineEval.matched
#print axioms JsProof.Test262.LineEval.reset
#print axioms JsProof.Test262.LineEval.withoutElse
#print axioms JsProof.Test262.LineEval.Matches.completion
#print axioms JsProof.Test262.LineEval.Direct
#print axioms JsProof.Test262.LineEval.direct
#print axioms JsProof.Test262.LineEval.Published
#print axioms JsProof.Test262.LineEval.published
#print axioms JsProof.Test262.LineEval.Final
#print axioms JsProof.Test262.LineEval.Final.postcondition
#print axioms JsProof.Test262.LineEval.Observed
#print axioms JsProof.Test262.LineEval.evaluated
#print axioms JsProof.Test262.LineEval.guardMessage
#print axioms JsProof.Test262.LineEval.assertion
#print axioms JsProof.Test262.LineEval.zero
#print axioms JsProof.Test262.LineEval.outerClause
#print axioms JsProof.Test262.LineEval.innerClause
#print axioms JsProof.Test262.LineEval.clauses
#print axioms JsProof.Test262.LineEval.isolated
#print axioms JsProof.Test262.LineEval.parse
#print axioms JsProof.Test262.LineEval.Pass
#print axioms JsProof.Test262.LineEval.verified
#print axioms JsProof.Test262.LineEval.Pass.replay
