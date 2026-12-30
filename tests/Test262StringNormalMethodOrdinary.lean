import Test262StringNormalMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNormalMethod.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringNormalMethod.lexAll s | none
  let c ← StringNormalMethod.parse ts
  return StringNormalMethod.check c

theorem generic : checked r#"function normalizeCase(){var item={toString:()=>"e\u0301",normalize:String.prototype.normalize};assert.sameValue(item.normalize(),"\u00e9");}if("normalize" in String.prototype){normalizeCase();}"# = some true := by kernel_rfl
theorem bad_form : checked r#"function normalizeCase(){assert.throws(RangeError,()=>"pq".normalize("nfc"),"bad form");assert.sameValue("x".normalize(),"x");}if("normalize" in String.prototype){normalizeCase();}"# = some true := by kernel_rfl
theorem repeatLoop : checked r#"function normalizeCase(){var first="";var second="";for(var n=0;n<5;n++){first+="\u00f1";second+="n\u0303";}assert.sameValue(first.normalize("NFD"),second);}if("normalize" in String.prototype){normalizeCase();}"# = some true := by kernel_rfl
theorem empty : checked r#"function normalizeCase(){var first="";var second="";for(var n=0;n<0;n++){first+="\u00f1";second+="n\u0303";}assert.sameValue(first.normalize("NFD"),second);}if("normalize" in String.prototype){normalizeCase();}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringNormalMethod.Ordinary.generic
#print axioms JsProof.Test262.StringNormalMethod.Ordinary.bad_form
#print axioms JsProof.Test262.StringNormalMethod.Ordinary.repeatLoop
#print axioms JsProof.Test262.StringNormalMethod.Ordinary.empty

end JsProof.Test262.StringNormalMethod.Ordinary
