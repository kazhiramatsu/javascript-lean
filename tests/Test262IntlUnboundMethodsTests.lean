import Test262Reflexivity
import Test262IntlUnboundMethods

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlUnboundMethods.Checks
open Objects Values




def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

def test (invoke : String) := accepts ("const pr=new Intl.PluralRules();let sr=pr['selectRange'];" ++
  "assert.sameValue(typeof sr,'function');assert.throws(TypeError,()=>{" ++ invoke ++ "});")

example : test "sr(17,4)" = true := by kernel_rfl
example : test "pr.selectRange(17,4)" = false := by kernel_rfl
example : test "sr.call(pr,17,4)" = false := by kernel_rfl
example : accepts ("const df=new Intl.DurationFormat();let f=df['formatToParts'];" ++
  "assert.sameValue(typeof f,'function');assert.throws(TypeError,()=>{f({hours:4,minutes:8,seconds:2});});") =
  true := by kernel_rfl

example : verify (.unbound .durationResults .none) = true := by kernel_rfl
example : verify (.unbound .range (.pair 4 0)) = true := by kernel_rfl
example : verify (.dates .parts [.clock,.ctor,.proto]) = true := by kernel_rfl
example : verify (.dates .dates [.literal,.array]) = false := by kernel_rfl

example : accepts ("const formatRange=Intl.DateTimeFormat.prototype.formatRange;" ++
  "assert.throws(TypeError,function(){formatRange.call(Intl.DateTimeFormat.prototype);},'slot');") =
  true := by kernel_rfl

#print axioms JsProof.Test262.IntlUnboundMethods.passBoth
end JsProof.Test262.IntlUnboundMethods.Checks
