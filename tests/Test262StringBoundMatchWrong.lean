import Test262StringBoundMatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBoundMatch.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringBoundMatch.lexAll s | none
  let c ← StringBoundMatch.parse ts
  return StringBoundMatch.check c

theorem letters_wrong : checked r#"var bound=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('"ec"'))[0] !== 'e')){throw new Test262Error('got '+ bound(eval('"ec"'))[0]);}"# = some false := by kernel_rfl
theorem wrong_case : checked r#"var bound=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('"obj"'))[0] !== 'Obj')){throw new Test262Error('got '+ bound(eval('"obj"'))[0]);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringBoundMatch.Wrong.letters_wrong
#print axioms JsProof.Test262.StringBoundMatch.Wrong.wrong_case

end JsProof.Test262.StringBoundMatch.Wrong
