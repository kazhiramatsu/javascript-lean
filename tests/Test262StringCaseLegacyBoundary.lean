import Test262StringCaseLegacy
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCaseLegacy.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_alias : accepted "var String='';if('x'.toUpperCase() !== 'X'){throw new Test262Error('a');}" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Test262Error='';if('x'.toUpperCase() !== 'X'){throw new Test262Error('a');}" = false := by kernel_rfl

theorem excluded_target : accepted "var x={};x.toLowerCase=String.prototype.toUpperCase;" = false := by kernel_rfl

theorem excluded_unknown : accepted "x.toLowerCase=String.prototype.toLowerCase;" = false := by kernel_rfl

theorem excluded_early : accepted "var x=y;var y={};" = false := by kernel_rfl

theorem excluded_open : accepted "var x={toString:function(){return external();}};" = false := by kernel_rfl

theorem excluded_locale : accepted "if('x'.toLocaleUpperCase() !== 'X'){throw new Test262Error('a');}" = false := by kernel_rfl

theorem excluded_coercion : accepted "if('ab'.toUpperCase() != new String('AB')){throw new Test262Error('a');}" = false := by kernel_rfl

theorem excluded_condition : accepted "if('ab'.toUpperCase() !== 'AB'){throw new Test262Error('bad'+run());}" = false := by kernel_rfl

theorem excluded_unreachable : accepted "if('ab'.toUpperCase() !== 'AB'){throw new Test262Error('bad'); other();}" = false := by kernel_rfl

theorem excluded_regex : accepted "var x=new RegExp('abc');x.toLowerCase=String.prototype.toLowerCase;" = false := by kernel_rfl

theorem excluded_mutation : accepted "var x={};x.toString=String.prototype.toLowerCase;" = false := by kernel_rfl

theorem excluded_signed : accepted "if(-Infinity.toUpperCase() !== '-INFINITY'){throw new Test262Error('bad');}" = false := by kernel_rfl

end JsProof.Test262.StringCaseLegacy.Boundary

#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_alias
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_target
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_early
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_open
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_locale
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_coercion
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_condition
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_unreachable
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_regex
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_mutation
#print axioms JsProof.Test262.StringCaseLegacy.Boundary.excluded_signed
