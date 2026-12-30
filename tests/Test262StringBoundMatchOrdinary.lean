import Test262StringBoundMatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBoundMatch.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringBoundMatch.lexAll s | none
  let c ← StringBoundMatch.parse ts
  return StringBoundMatch.check c

theorem first_lower : checked r#"var bound=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('"ob"'))[0] !== 'ob')){throw new Test262Error('got '+ bound(eval('"ob"'))[0]);}"# = some true := by kernel_rfl
theorem word_start : checked r#"var bound=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('"obj"'))[0] !== 'obj')){throw new Test262Error('got '+ bound(eval('"obj"'))[0]);}"# = some true := by kernel_rfl
theorem three_units : checked r#"var letter=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(letter(eval('"jec"'))[0] !== 'jec')){throw new Test262Error('got '+ letter(eval('"jec"'))[0]);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringBoundMatch.Ordinary.first_lower
#print axioms JsProof.Test262.StringBoundMatch.Ordinary.word_start
#print axioms JsProof.Test262.StringBoundMatch.Ordinary.three_units

end JsProof.Test262.StringBoundMatch.Ordinary
