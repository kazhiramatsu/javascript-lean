import Test262StringLocaleEquivalence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleEquivalence.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringLocaleEquivalence.lexAll s | return false
  return (StringLocaleEquivalence.parse ts).isSome

theorem excluded_direction : admitted r#"var pairs = [ // rows Ω
["Ñ","N\u0303"],
["ñ","n\u0303"],
// comment with Ḃ
];var i;for(i=0;i<pairs.length;i++){var pair=pairs[i];if(pair[0].localeCompare(pair[0])!==0){throw new Test262Error("mismatch "+pair[0]+"="+toU(pair[0])+" ≠ "+pair[1]+"="+toU(pair[1])+"!");}}function toU(s){var result="";var escape="\\u0000";var i;for(i=0;i<s.length;i++){var hex=s.charCodeAt(i).toString(16);result+=escape.substring(0,escape.length-hex.length)+hex;}return result;}"# = false := by kernel_rfl
theorem excluded_increment : admitted r#"var pairs = [ // rows Ω
["Ñ","N\u0303"],
["ñ","n\u0303"],
// comment with Ḃ
];var i;for(i=0;i<pairs.length;i
++){var pair=pairs[i];if(pair[0].localeCompare(pair[1])!==0){throw new Test262Error("mismatch "+pair[0]+"="+toU(pair[0])+" ≠ "+pair[1]+"="+toU(pair[1])+"!");}}function toU(s){var result="";var escape="\\u0000";var i;for(i=0;i<s.length;i++){var hex=s.charCodeAt(i).toString(16);result+=escape.substring(0,escape.length-hex.length)+hex;}return result;}"# = false := by kernel_rfl
theorem excluded_mismatch : admitted r#"var str1=new String("d");var str2=new String("\x64");if(str1.localeCompare(str1)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}
// next
var str2=new String("d");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}
// next
var str2=new String("\u0064");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}"# = false := by kernel_rfl
theorem excluded_repeated : admitted r#"var pairs = [ // rows Ω
["Ñ","N\u0303"],
["ñ","n\u0303"],
// comment with Ḃ
];var i;for(i=0;i<=pairs.length;i++){var pair=pairs[i];if(pair[0].localeCompare(pair[1])!==0){throw new Test262Error("mismatch "+pair[0]+"="+toU(pair[0])+" ≠ "+pair[1]+"="+toU(pair[1])+"!");}}function toU(s){var result="";var escape="\\u0000";var i;for(i=0;i<s.length;i++){var hex=s.charCodeAt(i).toString(16);result+=escape.substring(0,escape.length-hex.length)+hex;}return result;}"# = false := by kernel_rfl
theorem excluded_throw_break : admitted r#"var str1=new String("d");var str2=new String("\x64");if(str1.localeCompare(str2)!==0){throw
new Test262Error("unexpected "+str1.localeCompare(str2));}
// next
var str2=new String("d");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}
// next
var str2=new String("\u0064");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}"# = false := by kernel_rfl
theorem excluded_late_code : admitted r#"var str1=new String("d");var str2=new String("\x64");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}
// next
var str2=new String("d");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}
// next
var str2=new String("\u0064");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}str1 = null;"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"; var pairs = [ // rows Ω
["Ñ","N\u0303"],
["ñ","n\u0303"],
// comment with Ḃ
];var i;for(i=0;i<pairs.length;i++){var pair=pairs[i];if(pair[0].localeCompare(pair[1])!==0){throw new Test262Error("mismatch "+pair[0]+"="+toU(pair[0])+" ≠ "+pair[1]+"="+toU(pair[1])+"!");}}function toU(s){var result="";var escape="\\u0000";var i;for(i=0;i<s.length;i++){var hex=s.charCodeAt(i).toString(16);result+=escape.substring(0,escape.length-hex.length)+hex;}return result;}"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleEquivalence.Boundary.excluded_direction
#print axioms JsProof.Test262.StringLocaleEquivalence.Boundary.excluded_increment
#print axioms JsProof.Test262.StringLocaleEquivalence.Boundary.excluded_mismatch
#print axioms JsProof.Test262.StringLocaleEquivalence.Boundary.excluded_repeated
#print axioms JsProof.Test262.StringLocaleEquivalence.Boundary.excluded_throw_break
#print axioms JsProof.Test262.StringLocaleEquivalence.Boundary.excluded_late_code
#print axioms JsProof.Test262.StringLocaleEquivalence.Boundary.excluded_extra

end JsProof.Test262.StringLocaleEquivalence.Boundary
