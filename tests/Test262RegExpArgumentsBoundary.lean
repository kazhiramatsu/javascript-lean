import Test262RegExpArguments
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpArguments.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_name : accepted "var observed;var transform=function(){observed=arguments;};var rx=/x/;other.exec=function(){return [];};rx[Symbol.replace]('pmxy',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,3);assert.sameValue(observed[0],'undefined');assert.sameValue(observed[1],0);assert.sameValue(observed[2],'pmxy');" = false := by kernel_rfl

theorem excluded_assign : accepted "var observed;var transform=function(){observed=this;};/m(.)(q)?(.)/[Symbol.replace]('pmxy',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,6);assert.sameValue(observed[0],'mxy');assert.sameValue(observed[1],'x');assert.sameValue(observed[2],undefined);assert.sameValue(observed[3],'y');assert.sameValue(observed[4],1);assert.sameValue(observed[5],'pmxy');" = false := by kernel_rfl

theorem excluded_callback : accepted "var observed;var transform=function(){observed=arguments;};/m(.)(q)?(.)/[Symbol.replace]('pmxy',different);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,6);assert.sameValue(observed[0],'mxy');assert.sameValue(observed[1],'x');assert.sameValue(observed[2],undefined);assert.sameValue(observed[3],'y');assert.sameValue(observed[4],1);assert.sameValue(observed[5],'pmxy');" = false := by kernel_rfl

theorem excluded_prototype : accepted "var observed;var transform=function(){observed=arguments;};/m(.)(q)?(.)/[Symbol.replace]('pmxy',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.callee,6);assert.sameValue(observed[0],'mxy');assert.sameValue(observed[1],'x');assert.sameValue(observed[2],undefined);assert.sameValue(observed[3],'y');assert.sameValue(observed[4],1);assert.sameValue(observed[5],'pmxy');" = false := by kernel_rfl

theorem excluded_right : accepted "var observed;var transform=function(){observed=arguments;};/m(.)(q)?(.)/[Symbol.replace]('pmxy',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,6);assert.sameValue(observed[0],'mxy');assert.sameValue(observed[1],'x');assert.sameValue(observed[2],undefined);assert.sameValue(unknown[3],'y');assert.sameValue(observed[4],1);assert.sameValue(observed[5],'pmxy');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var arguments;var transform=function(){arguments=arguments;};/m(.)(q)?(.)/[Symbol.replace]('pmxy',transform);assert.notSameValue(arguments,undefined);assert.sameValue(arguments.length,6);assert.sameValue(arguments[0],'mxy');assert.sameValue(arguments[1],'x');assert.sameValue(arguments[2],undefined);assert.sameValue(arguments[3],'y');assert.sameValue(arguments[4],1);assert.sameValue(arguments[5],'pmxy');" = false := by kernel_rfl

theorem excluded_empty : accepted "var observed;var transform=function(){observed=arguments;};var rx=/x/;rx.exec=function(){return [1];};rx[Symbol.replace]('pmxy',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,3);assert.sameValue(observed[0],'undefined');assert.sameValue(observed[1],0);assert.sameValue(observed[2],'pmxy');" = false := by kernel_rfl

theorem excluded_unchecked : accepted "var observed;var transform=function(){observed=arguments;};var rx=/x/;rx.exec=function(){return [];};rx[Symbol.replace]('pmxy',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,3);assert.sameValue(observed[0],'undefined');assert.sameValue(observed[1],0);assert.sameValue(observed[2],'pmxy');observed.callee;" = false := by kernel_rfl

end JsProof.Test262.RegExpArguments.Boundary

#print axioms JsProof.Test262.RegExpArguments.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpArguments.Boundary.excluded_assign
#print axioms JsProof.Test262.RegExpArguments.Boundary.excluded_callback
#print axioms JsProof.Test262.RegExpArguments.Boundary.excluded_prototype
#print axioms JsProof.Test262.RegExpArguments.Boundary.excluded_right
#print axioms JsProof.Test262.RegExpArguments.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpArguments.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpArguments.Boundary.excluded_unchecked
