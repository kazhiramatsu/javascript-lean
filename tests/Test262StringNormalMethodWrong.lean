import Test262StringNormalMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNormalMethod.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringNormalMethod.lexAll s | none
  let c ← StringNormalMethod.parse ts
  return StringNormalMethod.check c

theorem unchanged : checked r#"function normalizeCase(){var item={toString:()=>"e\u0301",normalize:String.prototype.normalize};assert.sameValue(item.normalize(),"e\u0301");}if("normalize" in String.prototype){normalizeCase();}"# = some false := by kernel_rfl
theorem valid_form : checked r#"function normalizeCase(){assert.throws(RangeError,()=>"pq".normalize("NFC"),"bad form");assert.sameValue("x".normalize(),"x");}if("normalize" in String.prototype){normalizeCase();}"# = some false := by kernel_rfl
theorem wrong_form : checked r#"function normalizeCase(){var first="";var second="";for(var n=0;n<3;n++){first+="\u00f1";second+="n\u0303";}assert.sameValue(first.normalize("NFC"),second);}if("normalize" in String.prototype){normalizeCase();}"# = some false := by kernel_rfl
theorem followup : checked r#"function normalizeCase(){assert.throws(RangeError,()=>"pq".normalize("nfc"),"bad form");assert.sameValue("x".normalize(),"X");}if("normalize" in String.prototype){normalizeCase();}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringNormalMethod.Wrong.unchanged
#print axioms JsProof.Test262.StringNormalMethod.Wrong.valid_form
#print axioms JsProof.Test262.StringNormalMethod.Wrong.wrong_form
#print axioms JsProof.Test262.StringNormalMethod.Wrong.followup

end JsProof.Test262.StringNormalMethod.Wrong
