import Test262StringAnnexSubstr
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringAnnexSubstr.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem standard : accepted "assert.sameValue('petals'.substring(1,2),'et');" = false := by kernel_rfl

theorem unknown : accepted "assert.sameValue('petals'.substr(q),'');" = false := by kernel_rfl

theorem identifier : accepted "assert.sameValue('petals'.substr(n+1),'');" = false := by kernel_rfl

theorem omitted : accepted "assert.sameValue('petals'.substr(1,,2),'');" = false := by kernel_rfl

theorem declaration : accepted "var x=String.prototype.substr;" = false := by kernel_rfl

theorem indirect : accepted "var x=String.prototype.substr;assert.sameValue(x('abc',1),'bc');" = false := by kernel_rfl

theorem constant : accepted "const seen=0;var n={valueOf:function(){seen+=1;}};assert.sameValue('petals'.substr(0,n),'');assert.sameValue(seen,1);" = false := by kernel_rfl

theorem foreign : accepted "var seen=0;var n={valueOf:function(){other+=1;}};assert.sameValue('petals'.substr(0,n),'');assert.sameValue(seen,1);" = false := by kernel_rfl

theorem split_add : accepted "var seen=0;var n={valueOf:function(){seen+ =1;}};assert.sameValue('petals'.substr(0,n),'');assert.sameValue(seen,1);" = false := by kernel_rfl

theorem wider : accepted "var seen=0;var n={valueOf:function(){seen+=2;}};assert.sameValue('petals'.substr(0,n),'');assert.sameValue(seen,1);" = false := by kernel_rfl

theorem escape : accepted "var seen=0;var n={valueOf:function(){seen+=1;}};assert.sameValue('petals'.substr(0,n),'');assert.sameValue(seen,1);seen=3;" = false := by kernel_rfl

theorem corrupt : accepted "var seen=0;var n={valueOf2:function(){seen+=1;}};assert.sameValue('petals'.substr(0,n),'');assert.sameValue(seen,1);" = false := by kernel_rfl

theorem shadow : accepted "var String=0;var n={valueOf:function(){String+=1;}};assert.sameValue('petals'.substr(0,n),'');assert.sameValue(String,1);" = false := by kernel_rfl

theorem mixed : accepted "assert.sameValue('petals'.substr(2,1),'t');assert.sameValue('a'.slice(0),'a');" = false := by kernel_rfl

end JsProof.Test262.StringAnnexSubstr.Boundary

#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.standard
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.unknown
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.identifier
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.omitted
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.declaration
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.indirect
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.constant
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.foreign
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.split_add
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.wider
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.escape
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.corrupt
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.shadow
#print axioms JsProof.Test262.StringAnnexSubstr.Boundary.mixed
