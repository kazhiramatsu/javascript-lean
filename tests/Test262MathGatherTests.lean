import Test262MathGather
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathGather.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : invoke ops (.extreme true) base [.primitive (.number .nan),.object 7] =
    some (.normal .nan,after) := by kernel_rfl
example : invoke ops .hypot base [.primitive (.number .posInfinity),.object 5,.object 7] =
    some (.throwValue (.object 9),thrown) := by kernel_rfl
example : invoke ops .hypot base [] = some (.normal .posZero,base) := by kernel_rfl

example : inspect "assert.sameValue(Math.max({}), NaN,\"plain\");" = some true := by kernel_rfl
example : inspect "assert.sameValue(typeof Math.min,\"function\");assert.notSameValue(typeof Math.min.length,\"undefined\");assert.sameValue(Math.min.length,2);" = some true := by kernel_rfl
example : inspect "let valueOf_calls=0;const n={valueOf:function(){valueOf_calls++;}};Math.min(NaN,n);assert.sameValue(valueOf_calls,1,\"later\");" = some true := by kernel_rfl
example : inspect "var counter=0;assert.throws(Test262Error,function(){Math.hypot(-0,NaN,{valueOf:function(){throw new Test262Error();}},{valueOf:function(){counter++;}});});assert.sameValue(counter,0);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.max({}), 1,\"plain\");" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof Math.min,\"function\");assert.notSameValue(typeof Math.max.length,\"undefined\");assert.sameValue(Math.min.length,2);" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof Math.min,\"function\");assert.notSameValue(typeof Math.min.length,\"number\");assert.sameValue(Math.min.length,2);" = some false := by kernel_rfl
example : inspect "assert.sameValue(typeof Math.min,\"function\");assert.notSameValue(typeof Math.min.length,\"undefined\");assert.sameValue(Math.min.length,1);" = some false := by kernel_rfl
example : inspect "let valueOf_calls=0;const n={valueOf:function(){valueOf_calls\n++;}};Math.min(NaN,n);assert.sameValue(valueOf_calls,1,\"later\");" = none := by kernel_rfl
example : inspect "let valueOf_calls=0;const n={valueOf:function(){valueOf_calls++;}};Math.min(NaN,n);assert.sameValue(valueOf_calls,0,\"later\");" = some false := by kernel_rfl
example : inspect "var counter=0;assert.throws(Test262Error,function(){Math.hypot(-0,NaN,{valueOf:function(){throw\nnew Test262Error();}},{valueOf:function(){counter++;}});});assert.sameValue(counter,0);" = none := by kernel_rfl
example : inspect "var counter=0;assert.throws(Test262Error,function(){Math.hypot(-0,NaN,{valueOf:function(){throw new Test262Error();}},{valueOf:function(){counter++;}});});assert.sameValue(counter,1);" = some false := by kernel_rfl
example : inspect "var counter=0;assert.throws(Test262Error,function(){Math.hypot(-0,NaN,{valueOf:function(){throw new Test262Error();}},{valueOf:function(){counter++;}});});assert.sameValue(counter,0);counter++;" = none := by kernel_rfl

end JsProof.Test262.MathGather.Tests

#print axioms JsProof.Test262.MathGather.Val
#print axioms JsProof.Test262.MathGather.One
#print axioms JsProof.Test262.MathGather.collect
#print axioms JsProof.Test262.MathGather.Prefix
#print axioms JsProof.Test262.MathGather.Gathered
#print axioms JsProof.Test262.MathGather.one_iff
#print axioms JsProof.Test262.MathGather.Prefix.length
#print axioms JsProof.Test262.MathGather.Gathered.prepend
#print axioms JsProof.Test262.MathGather.Prefix.complete
#print axioms JsProof.Test262.MathGather.Prefix.stop
#print axioms JsProof.Test262.MathGather.Gathered.run
#print axioms JsProof.Test262.MathGather.collect_iff
#print axioms JsProof.Test262.MathGather.Gathered.deterministic
#print axioms JsProof.Test262.MathGather.values
#print axioms JsProof.Test262.MathGather.numbers
#print axioms JsProof.Test262.MathGather.Family
#print axioms JsProof.Test262.MathGather.Family.method
#print axioms JsProof.Test262.MathGather.Family.name
#print axioms JsProof.Test262.MathGather.invoke
#print axioms JsProof.Test262.MathGather.Called
#print axioms JsProof.Test262.MathGather.invoke_iff
#print axioms JsProof.Test262.MathGather.Called.unique
#print axioms JsProof.Test262.MathGather.Called.complete
#print axioms JsProof.Test262.MathGather.Called.cut
#print axioms JsProof.Test262.MathGather.nan_absorbs
#print axioms JsProof.Test262.MathGather.extreme_nan
#print axioms JsProof.Test262.MathGather.numeric_nan
#print axioms JsProof.Test262.MathGather.poisonCall
#print axioms JsProof.Test262.MathGather.initial
#print axioms JsProof.Test262.MathGather.Signature
#print axioms JsProof.Test262.MathGather.signature
#print axioms JsProof.Test262.MathGather.ordinary
#print axioms JsProof.Test262.MathGather.plain
#print axioms JsProof.Test262.MathGather.Action
#print axioms JsProof.Test262.MathGather.Effects
#print axioms JsProof.Test262.MathGather.Memory
#print axioms JsProof.Test262.MathGather.receiver
#print axioms JsProof.Test262.MathGather.base
#print axioms JsProof.Test262.MathGather.failed
#print axioms JsProof.Test262.MathGather.bumped
#print axioms JsProof.Test262.MathGather.inert
#print axioms JsProof.Test262.MathGather.hooks
#print axioms JsProof.Test262.MathGather.ops
#print axioms JsProof.Test262.MathGather.after
#print axioms JsProof.Test262.MathGather.incremented
#print axioms JsProof.Test262.MathGather.counted
#print axioms JsProof.Test262.MathGather.thrown
#print axioms JsProof.Test262.MathGather.aborted
#print axioms JsProof.Test262.MathGather.stops
#print axioms JsProof.Test262.MathGather.Program
#print axioms JsProof.Test262.MathGather.Program.family
#print axioms JsProof.Test262.MathGather.Observed
#print axioms JsProof.Test262.MathGather.Runs
#print axioms JsProof.Test262.MathGather.approved
#print axioms JsProof.Test262.MathGather.checked
#print axioms JsProof.Test262.MathGather.approved_iff
#print axioms JsProof.Test262.MathGather.lex
#print axioms JsProof.Test262.MathGather.Read.Terms
#print axioms JsProof.Test262.MathGather.Read.Reader
#print axioms JsProof.Test262.MathGather.Read.same
#print axioms JsProof.Test262.MathGather.Read.method
#print axioms JsProof.Test262.MathGather.Read.kind
#print axioms JsProof.Test262.MathGather.Read.number
#print axioms JsProof.Test262.MathGather.Read.text
#print axioms JsProof.Test262.MathGather.Read.direct
#print axioms JsProof.Test262.MathGather.Read.hook
#print axioms JsProof.Test262.MathGather.Read.count
#print axioms JsProof.Test262.MathGather.Read.counter
#print axioms JsProof.Test262.MathGather.Read.increment
#print axioms JsProof.Test262.MathGather.Read.scalar
#print axioms JsProof.Test262.MathGather.Read.before
#print axioms JsProof.Test262.MathGather.Read.abrupt
#print axioms JsProof.Test262.MathGather.parse
#print axioms JsProof.Test262.MathGather.Pass
#print axioms JsProof.Test262.MathGather.verified
#print axioms JsProof.Test262.MathGather.Pass.replay
#print axioms JsProof.Test262.MathGather.Pass.effects
