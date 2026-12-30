import Test262StringBoundMatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBoundMatch.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringBoundMatch.lexAll s | return false
  return (StringBoundMatch.parse ts).isSome

theorem excluded_unbound : admitted r#"var bound=String.prototype.match.bind(null); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('"ob"'))[0] !== 'ob')){throw new Test262Error('got '+ bound(eval('"ob"'))[0]);}"# = false := by kernel_rfl
theorem excluded_owner : admitted r#"var bound=String.prototype.match.bind(this); try{this.toString=Array.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('"ob"'))[0] !== 'ob')){throw new Test262Error('got '+ bound(eval('"ob"'))[0]);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Object=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(Object(eval('"ob"'))[0] !== 'ob')){throw new Test262Error('got '+ Object(eval('"ob"'))[0]);}"# = false := by kernel_rfl
theorem excluded_missing_guard : admitted r#"var bound=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)||(bound(eval('"ob"'))[0] !== 'ob')){throw new Test262Error('got '+ bound(eval('"ob"'))[0]);}"# = false := by kernel_rfl
theorem excluded_late : admitted r#"var bound=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('"ob"'))[0] === 'ob')){throw new Test262Error('got '+ bound(eval('"ob"'))[0]);}"# = false := by kernel_rfl
theorem excluded_other_pattern : admitted r#"var bound=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('"bj"'))[0] !== 'ob')){throw new Test262Error('got '+ bound(eval('"ob"'))[0]);}"# = false := by kernel_rfl
theorem excluded_flags : admitted r#"var bound=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('"a+"'))[0] !== 'a')){throw new Test262Error('got '+ bound(eval('"a+"'))[0]);}"# = false := by kernel_rfl
theorem excluded_expression : admitted r#"var bound=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('f()'))[0] !== 'ob')){throw new Test262Error('got '+ bound(eval('"ob"'))[0]);}"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var bound=String.prototype.match.bind(this); try{this.toString=Object.prototype.toString;}catch(err){;} if((this.toString===Object.prototype.toString)&&(bound(eval('"ob"'))[0] !== 'ob')){throw
new Test262Error('got '+ bound(eval('"ob"'))[0]);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringBoundMatch.Boundary.excluded_unbound
#print axioms JsProof.Test262.StringBoundMatch.Boundary.excluded_owner
#print axioms JsProof.Test262.StringBoundMatch.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringBoundMatch.Boundary.excluded_missing_guard
#print axioms JsProof.Test262.StringBoundMatch.Boundary.excluded_late
#print axioms JsProof.Test262.StringBoundMatch.Boundary.excluded_other_pattern
#print axioms JsProof.Test262.StringBoundMatch.Boundary.excluded_flags
#print axioms JsProof.Test262.StringBoundMatch.Boundary.excluded_expression
#print axioms JsProof.Test262.StringBoundMatch.Boundary.excluded_restricted

end JsProof.Test262.StringBoundMatch.Boundary
