import Test262StringSplitSequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitSequence.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringSplitSequence.lexAll s | return false
  return (StringSplitSequence.parse ts).isSome

theorem excluded_unseen_name : admitted r#"var l="";var a={toString:function(){x+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);"# = false := by kernel_rfl
theorem excluded_swapped_receiver : admitted r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(b,a);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);"# = false := by kernel_rfl
theorem excluded_misplaced : admitted r#"var l="";var a={valueOf:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var l="";var a={toString:function(){l+="x";return ":";}};var a={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);"# = false := by kernel_rfl
theorem excluded_return_gap : admitted r#"var l="";var a={toString:function(){l+="x";return
":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);"# = false := by kernel_rfl
theorem excluded_with_flag : admitted r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);assert.compareArray("/b".split(/(\/)/i,2),["","/"]);"# = false := by kernel_rfl
theorem excluded_shifted_slash : admitted r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);assert.compareArray("/b".split(/(/)/,2),["","/"]);"# = false := by kernel_rfl
theorem excluded_postlude : admitted r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);x();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitSequence.Boundary.excluded_unseen_name
#print axioms JsProof.Test262.StringSplitSequence.Boundary.excluded_swapped_receiver
#print axioms JsProof.Test262.StringSplitSequence.Boundary.excluded_misplaced
#print axioms JsProof.Test262.StringSplitSequence.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringSplitSequence.Boundary.excluded_return_gap
#print axioms JsProof.Test262.StringSplitSequence.Boundary.excluded_with_flag
#print axioms JsProof.Test262.StringSplitSequence.Boundary.excluded_shifted_slash
#print axioms JsProof.Test262.StringSplitSequence.Boundary.excluded_postlude

end JsProof.Test262.StringSplitSequence.Boundary
