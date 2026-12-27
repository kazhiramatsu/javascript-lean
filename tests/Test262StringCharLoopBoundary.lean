import Test262StringCharLoop
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCharLoop.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem relative : accepted "for(var n=0;n<4;n++){if('lamp'.at(n)!=='lamp'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('lamp'.charAt(n)));}}" = false := by kernel_rfl

theorem length : accepted "for(var n=0;n<4;n++){if('lamp'.charAt(n)!=='lamp'.substring(n,n+2)){throw new Test262Error('position '+(n+3)+' read '+('lamp'.charAt(n)));}}" = false := by kernel_rfl

theorem wrong_start : accepted "for(var n=0;n<4;n++){if('lamp'.charAt(n)!=='lamp'.substring(other,n+1)){throw new Test262Error('position '+(n+3)+' read '+('lamp'.charAt(n)));}}" = false := by kernel_rfl

theorem wrong_end : accepted "for(var n=0;n<4;n++){if('lamp'.charAt(n)!=='lamp'.substring(n,other+1)){throw new Test262Error('position '+(n+3)+' read '+('lamp'.charAt(n)));}}" = false := by kernel_rfl

theorem other_update : accepted "for(var n=0;n<4;m++){if('lamp'.charAt(n)!=='lamp'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('lamp'.charAt(n)));}}" = false := by kernel_rfl

theorem line_before : accepted "for(var n=0;n<4;n\n++){if('lamp'.charAt(n)!=='lamp'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('lamp'.charAt(n)));}}" = false := by kernel_rfl

theorem not_strict : accepted "for(var n=0;n<4;n++){if('lamp'.charAt(n)!='lamp'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('lamp'.charAt(n)));}}" = false := by kernel_rfl

theorem unknown : accepted "for(var n=0;n<4;n++){if('lamp'.charAt(n)!=='lamp'.substring(n,n+1)){throw new Test262Error('position '+g()+(n+3)+' read '+('lamp'.charAt(n)));}}" = false := by kernel_rfl

theorem extra : accepted "for(var n=0;n<4;n++){if('lamp'.charAt(n)!=='lamp'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('lamp'.charAt(n)));}}throw 'again';" = false := by kernel_rfl

theorem zero_step : accepted "for(var n=2;n<2;n++){if('a'.charAt(n)!=='a'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('a'.charAt(n)));}}" = false := by kernel_rfl

theorem negative_zero : accepted "for(var n=-0;n<2;n++){if('x'.charAt(n)!=='x'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('x'.charAt(n)));}}" = false := by kernel_rfl

theorem unbounded : accepted "for(var n=9007199254740991;n<9007199254740994;n++){if('x'.charAt(n)!=='x'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('x'.charAt(n)));}}" = false := by kernel_rfl

theorem too_many : accepted "for(var n=0;n<4097;n++){if('x'.charAt(n)!=='y'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('x'.charAt(n)));}}" = false := by kernel_rfl

end JsProof.Test262.StringCharLoop.Boundary

#print axioms JsProof.Test262.StringCharLoop.Boundary.relative
#print axioms JsProof.Test262.StringCharLoop.Boundary.length
#print axioms JsProof.Test262.StringCharLoop.Boundary.wrong_start
#print axioms JsProof.Test262.StringCharLoop.Boundary.wrong_end
#print axioms JsProof.Test262.StringCharLoop.Boundary.other_update
#print axioms JsProof.Test262.StringCharLoop.Boundary.line_before
#print axioms JsProof.Test262.StringCharLoop.Boundary.not_strict
#print axioms JsProof.Test262.StringCharLoop.Boundary.unknown
#print axioms JsProof.Test262.StringCharLoop.Boundary.extra
#print axioms JsProof.Test262.StringCharLoop.Boundary.zero_step
#print axioms JsProof.Test262.StringCharLoop.Boundary.negative_zero
#print axioms JsProof.Test262.StringCharLoop.Boundary.unbounded
#print axioms JsProof.Test262.StringCharLoop.Boundary.too_many
