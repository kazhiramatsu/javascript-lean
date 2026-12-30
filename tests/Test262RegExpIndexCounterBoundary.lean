import Test262RegExpIndexCounter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpIndexCounter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpIndexCounter.lexAll s | return false
  return (RegExpIndexCounter.parse ts).isSome

theorem excluded_bare_minus : admitted r#"var a=/./,n=2;a.lastIndex={toString:function(){n- -;}};a.exec("");assert.sameValue(n,1,"counter "+n);"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var a=/./,n=2;a.lastIndex={toString:function(){n
--;}};a.exec("");assert.sameValue(n,1,"counter "+n);"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var a=/./,n=2;a.lastIndex={valueOf:function(){n++;return
4;}};a.exec("");assert.sameValue(n,3,"counter "+n);"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"var a=/./,n=2;a.lastIndex={valueof:function(){n++;return 4;}};a.exec("");assert.sameValue(n,3,"counter "+n);"# = false := by kernel_rfl
theorem excluded_repeated : admitted r#"var a=/./,n=2;a.lastIndex={toString:function(){n++;return '0';},toString:function(){n++;return '0';}};a.exec("");assert.sameValue(n,4,"counter "+n);"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"var a=/./,n=2;a.lastIndex={valueOf:function(){n++;return 4;}};b.exec("");assert.sameValue(n,3,"counter "+n);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var a=/./,n=2;a.lastIndex={valueOf:function(n){n++;return 4;}};a.exec("");assert.sameValue(n,3,"counter "+n);"# = false := by kernel_rfl
theorem excluded_stateful : admitted r#"var a=/./g,n=2;a.lastIndex={valueOf:function(){n++;return 4;}};a.exec("");assert.sameValue(n,3,"counter "+n);"# = false := by kernel_rfl
theorem excluded_message : admitted r#"var a=/./,n=2;a.lastIndex={valueOf:function(){n++;return 4;}};a.exec("");assert.sameValue(n,3,"counter "+a);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpIndexCounter.Boundary.excluded_bare_minus
#print axioms JsProof.Test262.RegExpIndexCounter.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpIndexCounter.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpIndexCounter.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.RegExpIndexCounter.Boundary.excluded_repeated
#print axioms JsProof.Test262.RegExpIndexCounter.Boundary.excluded_unrelated
#print axioms JsProof.Test262.RegExpIndexCounter.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpIndexCounter.Boundary.excluded_stateful
#print axioms JsProof.Test262.RegExpIndexCounter.Boundary.excluded_message

end JsProof.Test262.RegExpIndexCounter.Boundary
