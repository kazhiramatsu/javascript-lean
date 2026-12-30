import Test262AsyncTargetUnary
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncTargetUnary.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : Spelling [47,47,120,10,102] := ⟨[47,120,10,102],.inr (.inl rfl)⟩
example : Spelling [32,102,10] := ⟨[10].drop 1,.inl rfl⟩
example : parseNumber [49,50] ≠ some .nan := by decide
example (strict : Bool) : Ended strict (.flag false) failure [.testError 0] :=
  rejected strict _ (by intro h;cases h)
example : inspect "new function(){assert.sameValue(+(new.target),NaN);};\n(function(){assert.sameValue(-new.target,NaN);})();\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,undefined);})();\nnew function(){assert.sameValue(typeof new.target,'function');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,-1);};\nnew function(){assert.sameValue(delete void typeof +-~!(new.target),true);};\nasyncTest(async function(){assert.sameValue(await new.target,undefined);});" = some true := by kernel_rfl
example : inspect "new function(){assert.sameValue(+(new.target),NaN);};\n(function(){assert.sameValue(-new.target,NaN);})();\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,undefined);})();\nnew function(){assert.sameValue(typeof new.target,'function');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,-1);};\nnew function(){assert.sameValue(delete void typeof +-~!(new.target),true);};\nasyncTest(async function(){assert.sameValue(await new.target,true);});" = some false := by kernel_rfl
example : inspect "new function(){assert.sameValue(+(new.target),NaN);};\n(function(){assert.sameValue(-new.target,NaN);})();\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,true);})();\nnew function(){assert.sameValue(typeof new.target,'function');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,-1);};\nnew function(){assert.sameValue(delete void typeof +-~!(new.target),true);};\nasyncTest(async function(){assert.sameValue(await new.target,undefined);});" = some false := by kernel_rfl
example : inspect "new function(){assert.sameValue(+(new.target),NaN);};\n(function(){assert.sameValue(-new.target,NaN);})();\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,undefined);})();\nnew function(){assert.sameValue(typeof new.target,'function');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,1);};\nnew function(){assert.sameValue(delete void typeof +-~!(new.target),true);};\nasyncTest(async function(){assert.sameValue(await new.target,undefined);});" = some false := by kernel_rfl
example : inspect "new function(){assert.sameValue(+(new.target),NaN);};\n(function(){assert.sameValue(-new.target,NaN);})();\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,undefined);})();\nnew function(){assert.sameValue(typeof new.target,'object');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,-1);};\nnew function(){assert.sameValue(delete void typeof +-~!(new.target),true);};\nasyncTest(async function(){assert.sameValue(await new.target,undefined);});" = some false := by kernel_rfl
example : inspect "new function(){assert.sameValue(+(new.target),NaN);};\n(function(){assert.sameValue(-new.target,NaN);})();\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,undefined);})();\nnew function(){assert.sameValue(typeof new.target,'function');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,-1);};\nnew function(){assert.sameValue(delete void typeof +-~!(new.target),true);};\nasyncTest(async\nfunction(){assert.sameValue(await new.target,undefined);});" = none := by kernel_rfl
example : inspect "new function(){assert.sameValue(+(new.target),NaN);};\n(function(){assert.sameValue(-new.target,NaN);})();\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,undefined);})();\nnew function(){assert.sameValue(typeof new.target,'function');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,-1);};\nnew function(){assert.sameValue(delete void typeof +-~!(new.target),true);};\nasyncTest(async function(){assert.sameValue(new.target,undefined);});" = none := by kernel_rfl
example : inspect "new function(){assert.sameValue(+(this),NaN);};\n(function(){assert.sameValue(-new.target,NaN);})();\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,undefined);})();\nnew function(){assert.sameValue(typeof new.target,'function');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,-1);};\nnew function(){assert.sameValue(delete void typeof +-~!(new.target),true);};\nasyncTest(async function(){assert.sameValue(await new.target,undefined);});" = none := by kernel_rfl
example : inspect "new function(){assert.sameValue(+(new.target),NaN);};\n(function(){assert.sameValue(-new.target,NaN);})();\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,undefined);})();\nnew function(){assert.sameValue(typeof new.target,'function');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,-1);};\nnew function(){assert.sameValue(delete void typeof ++-~!(new.target),true);};\nasyncTest(async function(){assert.sameValue(await new.target,undefined);});" = none := by kernel_rfl
example : inspect "new function(){assert.sameValue(+(new.target),NaN);};\n\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,undefined);})();\nnew function(){assert.sameValue(typeof new.target,'function');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,-1);};\nnew function(){assert.sameValue(delete void typeof +-~!(new.target),true);};\nasyncTest(async function(){assert.sameValue(await new.target,undefined);});" = none := by kernel_rfl
example : inspect "new function(){assert.sameValue(+(new.target),NaN);};\n(function(){assert.sameValue(-new.target,NaN);})();\nnew function(){assert.sameValue(!(new.target),false);};\n(function(){assert.sameValue(void new.target,undefined);})();\nnew function(){assert.sameValue(typeof new.target,'function');};\n(function(){assert.sameValue(delete (new.target),true);})();\nnew function(){assert.sameValue(~new.target,-1);};\nnew function(){assert.sameValue(delete void typeof +-~!(new.target),true);};\nasyncTest(async function(){assert.sameValue(await new.target,undefined);});asyncTest(async function(){assert.sameValue(await new.target,undefined);});" = none := by kernel_rfl

end JsProof.Test262.AsyncTargetUnary.Tests

#print axioms JsProof.Test262.AsyncTargetUnary.Spelling
#print axioms JsProof.Test262.AsyncTargetUnary.source
#print axioms JsProof.Test262.AsyncTargetUnary.invalid
#print axioms JsProof.Test262.AsyncTargetUnary.parseNumber
#print axioms JsProof.Test262.AsyncTargetUnary.not_numeric
#print axioms JsProof.Test262.AsyncTargetUnary.proto
#print axioms JsProof.Test262.AsyncTargetUnary.fnProto
#print axioms JsProof.Test262.AsyncTargetUnary.root
#print axioms JsProof.Test262.AsyncTargetUnary.created
#print axioms JsProof.Test262.AsyncTargetUnary.entered
#print axioms JsProof.Test262.AsyncTargetUnary.fn
#print axioms JsProof.Test262.AsyncTargetUnary.conversion
#print axioms JsProof.Test262.AsyncTargetUnary.ops
#print axioms JsProof.Test262.AsyncTargetUnary.ObservedNumber
#print axioms JsProof.Test262.AsyncTargetUnary.converted
#print axioms JsProof.Test262.AsyncTargetUnary.unary
#print axioms JsProof.Test262.AsyncTargetUnary.eval
#print axioms JsProof.Test262.AsyncTargetUnary.Evaluates
#print axioms JsProof.Test262.AsyncTargetUnary.eval_iff
#print axioms JsProof.Test262.AsyncTargetUnary.from_function
#print axioms JsProof.Test262.AsyncTargetUnary.deleting
#print axioms JsProof.Test262.AsyncTargetUnary.Probe
#print axioms JsProof.Test262.AsyncTargetUnary.Probe.input
#print axioms JsProof.Test262.AsyncTargetUnary.Probe.check
#print axioms JsProof.Test262.AsyncTargetUnary.bareHeap
#print axioms JsProof.Test262.AsyncTargetUnary.entry
#print axioms JsProof.Test262.AsyncTargetUnary.perform
#print axioms JsProof.Test262.AsyncTargetUnary.Probe.Ran
#print axioms JsProof.Test262.AsyncTargetUnary.invoked
#print axioms JsProof.Test262.AsyncTargetUnary.checked
#print axioms JsProof.Test262.AsyncTargetUnary.ran
#print axioms JsProof.Test262.AsyncTargetUnary.Tag
#print axioms JsProof.Test262.AsyncTargetUnary.World
#print axioms JsProof.Test262.AsyncTargetUnary.success
#print axioms JsProof.Test262.AsyncTargetUnary.failure
#print axioms JsProof.Test262.AsyncTargetUnary.start
#print axioms JsProof.Test262.AsyncTargetUnary.resume
#print axioms JsProof.Test262.AsyncTargetUnary.report
#print axioms JsProof.Test262.AsyncTargetUnary.Ended
#print axioms JsProof.Test262.AsyncTargetUnary.ended
#print axioms JsProof.Test262.AsyncTargetUnary.rejected
#print axioms JsProof.Test262.AsyncTargetUnary.Program
#print axioms JsProof.Test262.AsyncTargetUnary.approved
#print axioms JsProof.Test262.AsyncTargetUnary.Observed
#print axioms JsProof.Test262.AsyncTargetUnary.evaluated
#print axioms JsProof.Test262.AsyncTargetUnary.lex
#print axioms JsProof.Test262.AsyncTargetUnary.scanned
#print axioms JsProof.Test262.AsyncTargetUnary.target
#print axioms JsProof.Test262.AsyncTargetUnary.inner
#print axioms JsProof.Test262.AsyncTargetUnary.term
#print axioms JsProof.Test262.AsyncTargetUnary.expected
#print axioms JsProof.Test262.AsyncTargetUnary.headAssert
#print axioms JsProof.Test262.AsyncTargetUnary.tailAssert
#print axioms JsProof.Test262.AsyncTargetUnary.probe
#print axioms JsProof.Test262.AsyncTargetUnary.sequence
#print axioms JsProof.Test262.AsyncTargetUnary.parse
#print axioms JsProof.Test262.AsyncTargetUnary.Pass
#print axioms JsProof.Test262.AsyncTargetUnary.verified
#print axioms JsProof.Test262.AsyncTargetUnary.Pass.replay
