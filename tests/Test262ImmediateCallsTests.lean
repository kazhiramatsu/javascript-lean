import Test262ImmediateCalls
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ImmediateCalls.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

def stop (p : Program) := (run p).map Prod.fst
example : stop ⟨⟨3,4⟩,⟨5,5⟩,⟨6,6⟩⟩ = some .first := by kernel_rfl
example : stop ⟨⟨3,3⟩,⟨5,4⟩,⟨6,6⟩⟩ = some .second := by kernel_rfl
example : stop ⟨⟨3,3⟩,⟨5,5⟩,⟨6,4⟩⟩ = some .third := by kernel_rfl
example : stop ⟨⟨3,3⟩,⟨5,5⟩,⟨6,6⟩⟩ = some .pass := by kernel_rfl
example : stop ⟨⟨2^53+1,2^53⟩,⟨5,5⟩,⟨6,6⟩⟩ = none := by kernel_rfl

example : inspect "var x=function f1(){return 81;}();if(x!==81)throw new Test262Error(\"bad\");var y=function (){return 32;}();if(y!==32){throw new Test262Error(\"bad\");}var z=(function (){return 11;})();if(z!==11){throw new Test262Error(\"bad\");}" = some true := by kernel_rfl
example : inspect "var x=function f1(){return 81;}();if(x!==45)throw new Test262Error(\"bad\");var y=function (){return 32;}();if(y!==32){throw new Test262Error(\"bad\");}var z=(function (){return 11;})();if(z!==11){throw new Test262Error(\"bad\");}" = some false := by kernel_rfl
example : inspect "var x=function f1(){return 81;}();if(x!==81)throw new Test262Error(\"bad\");var y=function (){return 32;}();if(y!==5){throw new Test262Error(\"bad\");}var z=(function (){return 11;})();if(z!==11){throw new Test262Error(\"bad\");}" = some false := by kernel_rfl
example : inspect "var x=function f1(){return 81;}();if(x!==81)throw new Test262Error(\"bad\");var y=function (){return 32;}();if(y!==32){throw new Test262Error(\"bad\");}var z=(function (){return 11;})();if(z!==0){throw new Test262Error(\"bad\");}" = some false := by kernel_rfl
example : inspect "var x=function f1(){return 81;}();if(x! ==81)throw new Test262Error(\"bad\");var y=function (){return 32;}();if(y!==32){throw new Test262Error(\"bad\");}var z=(function (){return 11;})();if(z!==11){throw new Test262Error(\"bad\");}" = none := by kernel_rfl
example : inspect "var x=function f1(){return/* \n */81;}();if(x!==81)throw new Test262Error(\"bad\");var y=function (){return 32;}();if(y!==32){throw new Test262Error(\"bad\");}var z=(function (){return 11;})();if(z!==11){throw new Test262Error(\"bad\");}" = none := by kernel_rfl
example : inspect "var x=function f1(){return 81;}();if(x!==81)throw\nnew Test262Error(\"bad\");var y=function (){return 32;}();if(y!==32){throw new Test262Error(\"bad\");}var z=(function (){return 11;})();if(z!==11){throw new Test262Error(\"bad\");}" = none := by kernel_rfl
example : inspect "var x=function f1(){return 81;}();if(x!==81)throw new Test262Error(\"bad\");var x=function (){return 32;}();if(y!==32){throw new Test262Error(\"bad\");}var z=(function (){return 11;})();if(z!==11){throw new Test262Error(\"bad\");}" = none := by kernel_rfl
example : inspect "var x=function f1(){return 81;}();if(x!==81)throw new Test262Error(\"bad\");var y=function (){return 32;}();if(y!==32){throw new Test262Error(\"bad\");}var z=function (){return 11;})();if(z!==11){throw new Test262Error(\"bad\");}" = none := by kernel_rfl
example : inspect "var x=function f1(){return 81;}();if(x!==81)throw new Test262Error(\"bad\");var y=function (){return 32;}();if(y!==32){throw new Test262Error(\"bad\");}var z=(function (){return 11;})();if(z!==11){throw new Test262Error(\"bad\");}var q;" = none := by kernel_rfl

end JsProof.Test262.ImmediateCalls.Tests

#print axioms JsProof.Test262.ImmediateCalls.lex
#print axioms JsProof.Test262.ImmediateCalls.Check
#print axioms JsProof.Test262.ImmediateCalls.Program
#print axioms JsProof.Test262.ImmediateCalls.throwFailure
#print axioms JsProof.Test262.ImmediateCalls.readCall
#print axioms JsProof.Test262.ImmediateCalls.parse
#print axioms JsProof.Test262.ImmediateCalls.Check.holds
#print axioms JsProof.Test262.ImmediateCalls.Check.Passed
#print axioms JsProof.Test262.ImmediateCalls.Check.exact
#print axioms JsProof.Test262.ImmediateCalls.x
#print axioms JsProof.Test262.ImmediateCalls.y
#print axioms JsProof.Test262.ImmediateCalls.z
#print axioms JsProof.Test262.ImmediateCalls.one
#print axioms JsProof.Test262.ImmediateCalls.two
#print axioms JsProof.Test262.ImmediateCalls.three
#print axioms JsProof.Test262.ImmediateCalls.declared
#print axioms JsProof.Test262.ImmediateCalls.Declarations
#print axioms JsProof.Test262.ImmediateCalls.declarations
#print axioms JsProof.Test262.ImmediateCalls.allocated
#print axioms JsProof.Test262.ImmediateCalls.wrote
#print axioms JsProof.Test262.ImmediateCalls.leftObject
#print axioms JsProof.Test262.ImmediateCalls.middleObject
#print axioms JsProof.Test262.ImmediateCalls.rightObject
#print axioms JsProof.Test262.ImmediateCalls.left
#print axioms JsProof.Test262.ImmediateCalls.middle
#print axioms JsProof.Test262.ImmediateCalls.right
#print axioms JsProof.Test262.ImmediateCalls.Returns
#print axioms JsProof.Test262.ImmediateCalls.Step
#print axioms JsProof.Test262.ImmediateCalls.step
#print axioms JsProof.Test262.ImmediateCalls.Finished
#print axioms JsProof.Test262.ImmediateCalls.Effects
#print axioms JsProof.Test262.ImmediateCalls.approved
#print axioms JsProof.Test262.ImmediateCalls.approved_iff
#print axioms JsProof.Test262.ImmediateCalls.End
#print axioms JsProof.Test262.ImmediateCalls.outcome
#print axioms JsProof.Test262.ImmediateCalls.outcome_iff
#print axioms JsProof.Test262.ImmediateCalls.run
#print axioms JsProof.Test262.ImmediateCalls.early
#print axioms JsProof.Test262.ImmediateCalls.interrupted
#print axioms JsProof.Test262.ImmediateCalls.lastGuard
#print axioms JsProof.Test262.ImmediateCalls.Effects.completed
#print axioms JsProof.Test262.ImmediateCalls.Pass
#print axioms JsProof.Test262.ImmediateCalls.verified
#print axioms JsProof.Test262.ImmediateCalls.Pass.replay
