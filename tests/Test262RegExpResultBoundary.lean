import Test262RegExpResult
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpResult.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_inherited : accepted "var matcher=/u/;var result={index:0,0:'x',length:1,groups:{}};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace](\"xy\",\"$<toString>\"),\"?\");" = false := by kernel_rfl

theorem excluded_boxedMissing : accepted "var matcher=/u/;var result={index:0,0:'x',length:1,groups:'x'};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace](\"xy\",\"$<trim>\"),\"?\");" = false := by kernel_rfl

theorem excluded_proto : accepted "var matcher=/u/;var result={index:0,0:'x',length:1,__proto__:null};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace](\"xy\",\"@\"),\"@y\");" = false := by kernel_rfl

theorem excluded_twice : accepted "var matcher=/u/;var result={index:0,0:'x',length:1,0:'y'};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace](\"xy\",\"@\"),\"@y\");" = false := by kernel_rfl

theorem excluded_name : accepted "var Symbol=/u/;var result={index:0,0:'x',length:1};Symbol.exec=function(){return result;};assert.sameValue(Symbol[Symbol.replace](\"xy\",\"@\"),\"@y\");" = false := by kernel_rfl

theorem excluded_result : accepted "var matcher=/u/;var result={index:0,0:'x',length:1};matcher.exec=function(){return other;};assert.sameValue(matcher[Symbol.replace](\"xy\",\"@\"),\"@y\");" = false := by kernel_rfl

theorem excluded_extra : accepted "var matcher=/u/;var result={index:0,0:'x',length:1};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace](\"xy\",\"@\"),\"@y\");print();" = false := by kernel_rfl

theorem excluded_global : accepted "var matcher=/u/g;var result={index:0,0:'x',length:1};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace](\"xy\",\"@\"),\"@y\");" = false := by kernel_rfl

theorem excluded_unknown : accepted "var matcher=/u/u;var result={index:0,0:'x',length:1};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace](\"xy\",\"@\"),\"@y\");" = false := by kernel_rfl

theorem excluded_restricted : accepted "var matcher=/u/;var result={index:0,0:'x',length:1};matcher.exec=function(){return\nresult;};assert.sameValue(matcher[Symbol.replace](\"xy\",\"@\"),\"@y\");" = false := by kernel_rfl

theorem excluded_active : accepted "var matcher=/u/;var result={index:0,0:'x',length:1,groups:{get a(){return 1;}}};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace](\"xy\",\"@\"),\"@y\");" = false := by kernel_rfl

end JsProof.Test262.RegExpResult.Boundary

#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_inherited
#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_boxedMissing
#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_proto
#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_twice
#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_result
#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpResult.Boundary.excluded_active
