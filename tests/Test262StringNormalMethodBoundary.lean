import Test262StringNormalMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNormalMethod.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringNormalMethod.lexAll s | return false
  return (StringNormalMethod.parse ts).isSome

theorem excluded_guard : admitted r#"function normalizeCase(){var item={toString:()=>"e\u0301",normalize:String.prototype.normalize};assert.sameValue(item.normalize(),"\u00e9");}if("normalizeX" in String.prototype){normalizeCase();}"# = false := by kernel_rfl
theorem excluded_alternate : admitted r#"function normalizeCase(){assert.throws(TypeError,()=>"pq".normalize("nfc"),"bad form");assert.sameValue("x".normalize(),"x");}if("normalize" in String.prototype){normalizeCase();}"# = false := by kernel_rfl
theorem excluded_callee : admitted r#"function normalizeCase(){var item={toString:()=>"e\u0301",normalize:String.prototype.normalize};assert.sameValue(test.normalize(),"\u00e9");}if("normalize" in String.prototype){normalizeCase();}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function normalizeCase(){var String={toString:()=>"e\u0301",normalize:String.prototype.normalize};assert.sameValue(String.normalize(),"\u00e9");}if("normalize" in String.prototype){normalizeCase();}"# = false := by kernel_rfl
theorem excluded_function_body : admitted r#"function normalizeCase(){var item={toString:(x)=>"e\u0301",normalize:String.prototype.normalize};assert.sameValue(item.normalize(),"\u00e9");}if("normalize" in String.prototype){normalizeCase();}"# = false := by kernel_rfl
theorem excluded_other_source : admitted r#"function normalizeCase(){var first="";var second="";for(var n=0;n<3;n++){second+="\u00f1";second+="n\u0303";}assert.sameValue(first.normalize("NFD"),second);}if("normalize" in String.prototype){normalizeCase();}"# = false := by kernel_rfl
theorem excluded_spaced : admitted r#"function normalizeCase(){var first="";var second="";for(var n=0;n<3;n++){first+ ="\u00f1";second+="n\u0303";}assert.sameValue(first.normalize("NFD"),second);}if("normalize" in String.prototype){normalizeCase();}"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"function normalizeCase(){var first="";var second="";for(var n=0;n<3;n
++){first+="\u00f1";second+="n\u0303";}assert.sameValue(first.normalize("NFD"),second);}if("normalize" in String.prototype){normalizeCase();}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"function normalizeCase(){assert.throws(RangeError,()=>"pq".normalize("nfc"),"bad form");assert.sameValue("x".normalize(),"x");}if("normalize" in String.prototype){normalizeCase();}run();"# = false := by kernel_rfl
theorem excluded_limit : admitted r#"function normalizeCase(){var first="";var second="";for(var n=0;n<129;n++){first+="\u00f1";second+="n\u0303";}assert.sameValue(first.normalize("NFD"),second);}if("normalize" in String.prototype){normalizeCase();}"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringNormalMethod.Boundary.excluded_guard
#print axioms JsProof.Test262.StringNormalMethod.Boundary.excluded_alternate
#print axioms JsProof.Test262.StringNormalMethod.Boundary.excluded_callee
#print axioms JsProof.Test262.StringNormalMethod.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringNormalMethod.Boundary.excluded_function_body
#print axioms JsProof.Test262.StringNormalMethod.Boundary.excluded_other_source
#print axioms JsProof.Test262.StringNormalMethod.Boundary.excluded_spaced
#print axioms JsProof.Test262.StringNormalMethod.Boundary.excluded_postfix
#print axioms JsProof.Test262.StringNormalMethod.Boundary.excluded_extra
#print axioms JsProof.Test262.StringNormalMethod.Boundary.excluded_limit

end JsProof.Test262.StringNormalMethod.Boundary
