import Test262StringLocaleEquivalence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleEquivalence.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleEquivalence.lexAll s | none
  let c ← StringLocaleEquivalence.parse ts
  return StringLocaleEquivalence.check c

theorem boxed_d : checked r#"var str1=new String("d");var str2=new String("\x64");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}
// next
var str2=new String("d");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}
// next
var str2=new String("\u0064");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}"# = some true := by kernel_rfl
theorem accent : checked r#"var str1=new String("é");var str2=new String("e\u0301");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}
// next
var str2=new String("é");if(str1.localeCompare(str2)!==0){throw new Test262Error("unexpected "+str1.localeCompare(str2));}"# = some true := by kernel_rfl
theorem cases : checked r#"var pairs = [ // rows Ω
["Ñ","N\u0303"],
["ñ","n\u0303"],
// comment with Ḃ
];var i;for(i=0;i<pairs.length;i++){var pair=pairs[i];if(pair[0].localeCompare(pair[1])!==0){throw new Test262Error("mismatch "+pair[0]+"="+toU(pair[0])+" ≠ "+pair[1]+"="+toU(pair[1])+"!");}}function toU(s){var result="";var escape="\\u0000";var i;for(i=0;i<s.length;i++){var hex=s.charCodeAt(i).toString(16);result+=escape.substring(0,escape.length-hex.length)+hex;}return result;}"# = some true := by kernel_rfl
theorem syllable : checked r#"var pairs = [ // rows Ω
["\u1102\u1161","나"],
// comment with Ḃ
];var i;for(i=0;i<pairs.length;i++){var pair=pairs[i];if(pair[0].localeCompare(pair[1])!==0){throw new Test262Error("mismatch "+pair[0]+"="+toU(pair[0])+" ≠ "+pair[1]+"="+toU(pair[1])+"!");}}function toU(s){var result="";var escape="\\u0000";var i;for(i=0;i<s.length;i++){var hex=s.charCodeAt(i).toString(16);result+=escape.substring(0,escape.length-hex.length)+hex;}return result;}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleEquivalence.Ordinary.boxed_d
#print axioms JsProof.Test262.StringLocaleEquivalence.Ordinary.accent
#print axioms JsProof.Test262.StringLocaleEquivalence.Ordinary.cases
#print axioms JsProof.Test262.StringLocaleEquivalence.Ordinary.syllable

end JsProof.Test262.StringLocaleEquivalence.Ordinary
