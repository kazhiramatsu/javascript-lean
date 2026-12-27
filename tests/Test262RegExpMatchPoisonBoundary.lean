import Test262RegExpMatchPoison
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchPoison.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_method : accepted "var current=/\\w/g;current.constructor={[Symbol.species](){return Object.defineProperty(/./,'global',{get(){throw new Test262Error();}});}};current[Symbol.matchAll]('check');" = false := by kernel_rfl

theorem excluded_flag : accepted "var current=/\\w/g;current.constructor={[Symbol.species]:function(){return Object.defineProperty(/./,'Global',{get(){throw new Test262Error();}});}};current[Symbol.matchAll]('check');" = false := by kernel_rfl

theorem excluded_bad_key : accepted "var current=/\\w/g;current.constructor={[Symbol.match]:function(){return Object.defineProperty(/./,'global',{get(){throw new Test262Error();}});}};current[Symbol.matchAll]('check');" = false := by kernel_rfl

theorem excluded_unknown : accepted "var current=/\\w/g;current.constructor={[Symbol.species]:function(){return Object.defineProperty(/./,'global',{get(){return true;}});}};current[Symbol.matchAll]('check');" = false := by kernel_rfl

theorem excluded_wrong_receiver : accepted "var current=/\\w/g;current.constructor={[Symbol.species]:function(){return Object.defineProperty(/./,'global',{get(){throw new Test262Error();}});}};other[Symbol.matchAll]('check');" = false := by kernel_rfl

theorem excluded_unreachable : accepted "var current=/\\w/g;current.constructor={[Symbol.species]:function(){return\nObject.defineProperty(/./,'global',{get(){throw new Test262Error();}});}};current[Symbol.matchAll]('check');" = false := by kernel_rfl

end JsProof.Test262.RegExpMatchPoison.Boundary

#print axioms JsProof.Test262.RegExpMatchPoison.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpMatchPoison.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpMatchPoison.Boundary.excluded_bad_key
#print axioms JsProof.Test262.RegExpMatchPoison.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpMatchPoison.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.RegExpMatchPoison.Boundary.excluded_unreachable
