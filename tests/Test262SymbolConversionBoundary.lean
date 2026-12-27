import Test262SymbolConversion
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SymbolConversion.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow : accepted "var seen,Symbol;Symbol={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';}};seen='';Symbol(Symbol);assert.sameValue(seen,'tv');" = false := by kernel_rfl

theorem alias : accepted "var seen,seen;seen={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';}};seen='';Symbol(seen);assert.sameValue(seen,'tv');" = false := by kernel_rfl

theorem different : accepted "var seen,input;input={toString:function(){x+='t';return {};},valueOf:function(){seen+='v';}};seen='';Symbol(input);assert.sameValue(seen,'tv');" = false := by kernel_rfl

theorem duplicate : accepted "var seen,input;input={toString:function(){seen+='t';return {};},toString:function(){seen+='v';}};seen='';Symbol(input);assert.sameValue(seen,'tv');" = false := by kernel_rfl

theorem wrongInput : accepted "var seen,input;input={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';}};seen='';Symbol(other);assert.sameValue(seen,'tv');" = false := by kernel_rfl

theorem wrongLog : accepted "var seen,input;input={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';}};seen='';Symbol(input);assert.sameValue(input,'tv');" = false := by kernel_rfl

theorem wrongBind : accepted "var seen,input;other={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';}};seen='';Symbol(input);assert.sameValue(seen,'tv');" = false := by kernel_rfl

theorem newline : accepted "var seen,input;input={toString:function(){seen+='t';return\n{};},valueOf:function(){seen+='v';}};seen='';Symbol(input);assert.sameValue(seen,'tv');" = false := by kernel_rfl

theorem trailing : accepted "var seen,input;input={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';}};seen='';Symbol(input);assert.sameValue(seen,'tv');bad();" = false := by kernel_rfl

end JsProof.Test262.SymbolConversion.Boundary

#print axioms JsProof.Test262.SymbolConversion.Boundary.shadow
#print axioms JsProof.Test262.SymbolConversion.Boundary.alias
#print axioms JsProof.Test262.SymbolConversion.Boundary.different
#print axioms JsProof.Test262.SymbolConversion.Boundary.duplicate
#print axioms JsProof.Test262.SymbolConversion.Boundary.wrongInput
#print axioms JsProof.Test262.SymbolConversion.Boundary.wrongLog
#print axioms JsProof.Test262.SymbolConversion.Boundary.wrongBind
#print axioms JsProof.Test262.SymbolConversion.Boundary.newline
#print axioms JsProof.Test262.SymbolConversion.Boundary.trailing
