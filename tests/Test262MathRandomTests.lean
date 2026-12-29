import Test262MathRandom
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathRandom.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : admissible .posZero = true := by kernel_rfl
example : admissible (.signed false ⟨1,by decide⟩) = true := by kernel_rfl
example : admissible (.signed false ⟨4607182418800017407,by decide⟩) = true := by kernel_rfl
example : admissible .negZero = false := by kernel_rfl
example : MathRandom.throws .negZero = false := by kernel_rfl
example : admissible (.ofInt 1) = false := by kernel_rfl
example : MathRandom.throws (.ofInt 1) = true := by kernel_rfl
example : admissible .nan = false := by kernel_rfl
example : admissible .posInfinity = false := by kernel_rfl
example : admissible (.ofInt (-1)) = false := by kernel_rfl

example (p : Program) (valid : Runs p) (f : Number → Text) (stream : Nat → Number)
    (range : Ranged stream) {events final} (observed : Walk p f stream 0 none events final) :
    events.length = p.bound ∧ final = some (stream (p.bound-1)) := by
  obtain ⟨eq,after⟩ := observed.unique (valid.universal stream range f)
  exact ⟨eq ▸ history_count,after⟩

example : inspect "for(var i=0;i<3;i++){var val=Math.random();assert.sameValue(typeof val,'number','tag='+val);assert.notSameValue(val,NaN,'nan');if(val<0||val>=1){throw new Test262Error('invalid'+val);}}" = some true := by kernel_rfl
example : inspect "for(var i=0;i<0;i++){var val=Math.random();assert.sameValue(typeof val,'number','tag='+val);assert.notSameValue(val,NaN,'nan');if(val<0||val>=1){throw new Test262Error('invalid'+val);}}" = some false := by kernel_rfl
example : inspect "for(var i=0;i<9007199254740993;i++){var val=Math.random();assert.sameValue(typeof val,'number','tag='+val);assert.notSameValue(val,NaN,'nan');if(val<0||val>=1){throw new Test262Error('invalid'+val);}}" = some false := by kernel_rfl
example : inspect "for(var i=0;i<3;i++){var val=Math.random();assert.sameValue(typeof val,'string','tag='+val);assert.notSameValue(val,NaN,'nan');if(val<0||val>=1){throw new Test262Error('invalid'+val);}}" = some false := by kernel_rfl
example : inspect "for(var i=0;i<3;i++){var val=Math.random();assert.sameValue(typeof val,'number','tag='+val);assert.notSameValue(val,NaN,'nan');if(val<0||val>=1){throw\nnew Test262Error('invalid'+val);}}" = none := by kernel_rfl
example : inspect "for(var i=0;i<3;i++){var val=Math.random();assert.sameValue(typeof val,'number','tag='+val);assert.notSameValue(val,NaN,'nan');if(val<0&&val>=1){throw new Test262Error('invalid'+val);}}" = none := by kernel_rfl
example : inspect "for(var i=0;i<3;i++){var val=Math.random();assert.sameValue(typeof val,'number','tag='+val);assert.notSameValue(val,NaN,'nan');if(val<0||val>=2){throw new Test262Error('invalid'+val);}}" = none := by kernel_rfl
example : inspect "for(var i=0;i<3;i++){var val=Math.random(1);assert.sameValue(typeof val,'number','tag='+val);assert.notSameValue(val,NaN,'nan');if(val<0||val>=1){throw new Test262Error('invalid'+val);}}" = none := by kernel_rfl
example : inspect "for(var i=0;i<3;i++){let val=Math.random();assert.sameValue(typeof val,'number','tag='+val);assert.notSameValue(val,NaN,'nan');if(val<0||val>=1){throw new Test262Error('invalid'+val);}}" = none := by kernel_rfl
example : inspect "for(var i=0;i<3;i++){var val=Math.random();assert.sameValue(typeof val,'number','tag='+val);assert.sameValue(val,NaN,'nan');if(val<0||val>=1){throw new Test262Error('invalid'+val);}}" = none := by kernel_rfl

end JsProof.Test262.MathRandom.Tests

#print axioms JsProof.Test262.MathRandom.throws
#print axioms JsProof.Test262.MathRandom.admissible
#print axioms JsProof.Test262.MathRandom.Sample
#print axioms JsProof.Test262.MathRandom.admissible_iff
#print axioms JsProof.Test262.MathRandom.Sample.finite
#print axioms JsProof.Test262.MathRandom.Sample.notNaN
#print axioms JsProof.Test262.MathRandom.Sample.guard
#print axioms JsProof.Test262.MathRandom.Ranged
#print axioms JsProof.Test262.MathRandom.ranged_zero
#print axioms JsProof.Test262.MathRandom.Program
#print axioms JsProof.Test262.MathRandom.tag
#print axioms JsProof.Test262.MathRandom.typeOf
#print axioms JsProof.Test262.MathRandom.Event
#print axioms JsProof.Test262.MathRandom.trace
#print axioms JsProof.Test262.MathRandom.Body
#print axioms JsProof.Test262.MathRandom.body_iff
#print axioms JsProof.Test262.MathRandom.Body.no_throw
#print axioms JsProof.Test262.MathRandom.Body.erase_display
#print axioms JsProof.Test262.MathRandom.condition
#print axioms JsProof.Test262.MathRandom.condition_iff
#print axioms JsProof.Test262.MathRandom.increment
#print axioms JsProof.Test262.MathRandom.history
#print axioms JsProof.Test262.MathRandom.history_count
#print axioms JsProof.Test262.MathRandom.Walk
#print axioms JsProof.Test262.MathRandom.Walk.unique
#print axioms JsProof.Test262.MathRandom.last
#print axioms JsProof.Test262.MathRandom.walk
#print axioms JsProof.Test262.MathRandom.Tokens
#print axioms JsProof.Test262.MathRandom.lex
#print axioms JsProof.Test262.MathRandom.parse
#print axioms JsProof.Test262.MathRandom.approved
#print axioms JsProof.Test262.MathRandom.Runs
#print axioms JsProof.Test262.MathRandom.Runs.expected
#print axioms JsProof.Test262.MathRandom.approved_iff
#print axioms JsProof.Test262.MathRandom.Pass
#print axioms JsProof.Test262.MathRandom.verified
#print axioms JsProof.Test262.MathRandom.Pass.replay
#print axioms JsProof.Test262.MathRandom.Pass.safety
