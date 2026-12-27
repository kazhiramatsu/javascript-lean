import Test262StringPrimitiveCall
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPrimitiveCall.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem mutate : accepted "Number.NaN=4;if('lemon'.charAt(Number.NaN)!=='l'){throw new Test262Error('unit '+('lemon'.charAt(Number.NaN)));}" = false := by kernel_rfl

theorem foreign : accepted "if('lemon'.charAt(String.NaN)!=='l'){throw new Test262Error('unit '+('lemon'.charAt(String.NaN)));}" = false := by kernel_rfl

theorem bracket : accepted "if('lemon'.charAt(Number['NaN'])!=='l'){throw new Test262Error('unit '+('lemon'.charAt(Number['NaN'])));}" = false := by kernel_rfl

theorem unknown : accepted "if('lemon'.charAt(someName)!=='l'){throw new Test262Error('unit '+('lemon'.charAt(someName)));}" = false := by kernel_rfl

theorem not_number : accepted "if('lemon'.charAt(Number())!=='l'){throw new Test262Error('unit '+('lemon'.charAt(Number())));}" = false := by kernel_rfl

theorem spread : accepted "assert.sameValue('apricot'.indexOf([...'ap']),-1);" = false := by kernel_rfl

theorem hole : accepted "assert.sameValue('apricot'.indexOf([,'p']),-1);" = false := by kernel_rfl

theorem nested : accepted "assert.sameValue('apricot'.indexOf([['a'],'p']),-1);" = false := by kernel_rfl

theorem other_call : accepted "assert.sameValue('z12.375z'.split(12.375),1);" = false := by kernel_rfl

theorem tail : accepted "assert.sameValue('z12.375z'.indexOf(12.375),1);f();" = false := by kernel_rfl

theorem getter : accepted "assert.sameValue('x'.charAt({get length(){throw 2;}}),'x');" = false := by kernel_rfl

theorem diagnostic : accepted "if('lemon'.charAt(-0.0)!=='l'){throw new Test262Error(f()+('lemon'.charAt(-0.0)));}" = false := by kernel_rfl

theorem loose : accepted "if('lemon'.charAt(0)!='l'){throw new Test262Error('unit '+('lemon'.charAt(0)));}" = false := by kernel_rfl

end JsProof.Test262.StringPrimitiveCall.Boundary

#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.mutate
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.foreign
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.bracket
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.unknown
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.not_number
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.spread
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.hole
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.nested
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.other_call
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.tail
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.getter
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.diagnostic
#print axioms JsProof.Test262.StringPrimitiveCall.Boundary.loose
