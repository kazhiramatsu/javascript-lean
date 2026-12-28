import Test262LengthOperand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.LengthOperand.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := LengthOperand.lexAll s | none
  let c ← LengthOperand.parse ts
  return LengthOperand.check c

theorem hidden_length : checked r#"var list=[];var a=false;var b=false;var base={value:{valueOf:function(){a=true;return 7;}}};var Link=function(){};Link.prototype=base;var portion=new Link();Object.defineProperty(portion,"value",{value:{toString:function(){b=true;return "6";}}});Object.defineProperties(list,{length:portion});assert.sameValue(list.length,7);"# = some false := by kernel_rfl
theorem unexpected_inherited : checked r#"var list=[];var a=false;var b=false;var base={value:{valueOf:function(){a=true;return 7;}}};var Link=function(){};Link.prototype=base;var portion=new Link();Object.defineProperties(list,{length:portion});assert(b);"# = some false := by kernel_rfl
theorem string_hint : checked r#"var result=[];var early=false;var late=false;var key={toString:function(){late=true;return "3";},valueOf:function(){early=true;return 12;}};Object.defineProperty(result,"length",{value:key});assert(late);"# = some false := by kernel_rfl
theorem early_failure : checked r#"var numbers = [];var one=false;var more=false;var n={valueOf:function(){one=true;return [1];},toString:function(){more=true;return {};}};assert.throws(TypeError,function(){Object.defineProperties(numbers,{length:{value:n}});});assert.sameValue(more,false);"# = some false := by kernel_rfl
theorem wrong_length : checked r#"var row=[]; var marked=false;assert.throws(RangeError,function(){Object.defineProperty(row,"length",{value:{valueOf:function(){marked=true;return "3.75";}}});});assert.sameValue(row.length,3);"# = some false := by kernel_rfl
theorem wrong_radix : checked r#"var cells=[];Object.defineProperty(cells,"length",{value:"0x23"});assert.sameValue(cells.length,23);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.LengthOperand.Wrong.hidden_length
#print axioms JsProof.Test262.LengthOperand.Wrong.unexpected_inherited
#print axioms JsProof.Test262.LengthOperand.Wrong.string_hint
#print axioms JsProof.Test262.LengthOperand.Wrong.early_failure
#print axioms JsProof.Test262.LengthOperand.Wrong.wrong_length
#print axioms JsProof.Test262.LengthOperand.Wrong.wrong_radix

end JsProof.Test262.LengthOperand.Wrong
