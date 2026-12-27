import Test262StringSplit
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplit.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem cross_receiver : accepted "var x=\"ab\"; var y=q.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],\"a\"); assert.sameValue(y[1],\"b\");" = false := by kernel_rfl

theorem shadow : accepted "var Array=\"ab\"; var y=Array.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],\"a\"); assert.sameValue(y[1],\"b\");" = false := by kernel_rfl

theorem ambient : accepted "var x=\"a\"; Intrinsic.prototype.split=String.prototype.split; var y=x.split(); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],\"a\");" = false := by kernel_rfl

theorem regexp_flags : accepted "var y=\"a\".split(/a/g); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],\"\"); assert.sameValue(y[1],\"\");" = false := by kernel_rfl

theorem capture : accepted "var y=\"a\".split(/(a)/); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,3); assert.sameValue(y[0],\"\"); assert.sameValue(y[1],\"a\"); assert.sameValue(y[2],\"\");" = false := by kernel_rfl

theorem malformed_pattern : accepted "var y=\"b\".split(new RegExp(\"[\")); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],\"b\");" = false := by kernel_rfl

theorem missing_separator : accepted "var x=\"v\"; var p=/x/; var y=x.split(); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],\"v\");" = false := by kernel_rfl

theorem mismatched_alias : accepted "var x=\"v\"; var p=/x/; var y=x.split(q); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],\"v\");" = false := by kernel_rfl

theorem loop_start : accepted "var x=\"ab\"; var y=x.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,x.length); for(var i=1; i<x.length; i++){ assert.sameValue(x.charAt(i), y[i]); }" = false := by kernel_rfl

theorem loop_advances : accepted "var x=\"ab\"; var y=x.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,x.length); for(var i=0; i<x.length; j++){ assert.sameValue(x.charAt(i), y[i]); }" = false := by kernel_rfl

theorem loop_comparison : accepted "var x=\"ab\"; var y=x.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,x.length); for(var i=0; i<=x.length; i++){ assert.sameValue(x.charAt(i), y[i]); }" = false := by kernel_rfl

theorem loop_newline : accepted "var x=\"ab\"; var y=x.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,x.length); for(var i=0; i<x.length; i\n++){ assert.sameValue(x.charAt(i), y[i]); }" = false := by kernel_rfl

theorem loop_shadow : accepted "var x=\"ab\"; var y=x.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,x.length); for(var x=0; i<x.length; i++){ assert.sameValue(x.charAt(i), y[i]); }" = false := by kernel_rfl

theorem loop_key : accepted "var x=\"ab\"; var y=x.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,x.length); for(var i=0; i<x.length; i++){ assert.sameValue(x.charAt(i), y[j]); }" = false := by kernel_rfl

theorem loop_call : accepted "var x=\"ab\"; var y=x.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,x.length); for(var i=0; i<x.length; i++){ assert.sameValue(x.codePointAt(i), y[i]); }" = false := by kernel_rfl

theorem wrong_constructor : accepted "var x=\"ab\"; var y=x.split(\"\"); assert.sameValue(y.constructor,Object); assert.sameValue(y.length,2); assert.sameValue(y[0],\"a\"); assert.sameValue(y[1],\"b\");" = false := by kernel_rfl

theorem an_index_missing : accepted "var x=\"ab\"; var y=x.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],\"a\"); assert.sameValue(y[0],\"b\");" = false := by kernel_rfl

theorem extra_call : accepted "var x=\"ab\"; var y=x.split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],\"a\"); assert.sameValue(y[1],\"b\"); y.pop();" = false := by kernel_rfl

end JsProof.Test262.StringSplit.Boundary

#print axioms JsProof.Test262.StringSplit.Boundary.cross_receiver
#print axioms JsProof.Test262.StringSplit.Boundary.shadow
#print axioms JsProof.Test262.StringSplit.Boundary.ambient
#print axioms JsProof.Test262.StringSplit.Boundary.regexp_flags
#print axioms JsProof.Test262.StringSplit.Boundary.capture
#print axioms JsProof.Test262.StringSplit.Boundary.malformed_pattern
#print axioms JsProof.Test262.StringSplit.Boundary.missing_separator
#print axioms JsProof.Test262.StringSplit.Boundary.mismatched_alias
#print axioms JsProof.Test262.StringSplit.Boundary.loop_start
#print axioms JsProof.Test262.StringSplit.Boundary.loop_advances
#print axioms JsProof.Test262.StringSplit.Boundary.loop_comparison
#print axioms JsProof.Test262.StringSplit.Boundary.loop_newline
#print axioms JsProof.Test262.StringSplit.Boundary.loop_shadow
#print axioms JsProof.Test262.StringSplit.Boundary.loop_key
#print axioms JsProof.Test262.StringSplit.Boundary.loop_call
#print axioms JsProof.Test262.StringSplit.Boundary.wrong_constructor
#print axioms JsProof.Test262.StringSplit.Boundary.an_index_missing
#print axioms JsProof.Test262.StringSplit.Boundary.extra_call
