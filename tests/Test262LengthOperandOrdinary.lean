import Test262LengthOperand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.LengthOperand.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := LengthOperand.lexAll s | none
  let c ← LengthOperand.parse ts
  return LengthOperand.check c

theorem shadowing_length : checked r#"var list=[];var a=false;var b=false;var base={value:{valueOf:function(){a=true;return 7;}}};var Link=function(){};Link.prototype=base;var portion=new Link();Object.defineProperty(portion,"value",{value:{toString:function(){b=true;return "6";}}});Object.defineProperties(list,{length:portion});assert(b);assert.sameValue(a,false);assert.sameValue(list.length,6);"# = some true := by kernel_rfl
theorem inherited_length : checked r#"var list=[];var a=false;var b=false;var base={value:{valueOf:function(){a=true;return 7;}}};var Link=function(){};Link.prototype=base;var portion=new Link();Object.defineProperties(list,{length:portion});assert(a);assert.sameValue(b,false);assert.sameValue(list.length,7);"# = some true := by kernel_rfl
theorem number_hint : checked r#"var result=[];var early=false;var late=false;var key={toString:function(){late=true;return "3";},valueOf:function(){early=true;return 12;}};Object.defineProperty(result,"length",{value:key});assert.sameValue(result.length,12);assert(early);assert.sameValue(late,false);"# = some true := by kernel_rfl
theorem both_objects : checked r#"var numbers = [];var one=false;var more=false;var n={valueOf:function(){one=true;return [1];},toString:function(){more=true;return {};}};assert.throws(TypeError,function(){Object.defineProperties(numbers,{length:{value:n}});});assert(more);assert(one);assert.sameValue(numbers.length,0);"# = some true := by kernel_rfl
theorem bad_fraction : checked r#"var row=[]; var marked=false;assert.throws(RangeError,function(){Object.defineProperty(row,"length",{value:{valueOf:function(){marked=true;return "3.75";}}});});assert(marked); assert.sameValue(row.length,0);"# = some true := by kernel_rfl
theorem hex_units : checked r#"var cells=[];Object.defineProperty(cells,"length",{value:"0x23"});assert.sameValue(cells.length,0X023);"# = some true := by kernel_rfl
theorem fallback_units : checked r#"var row=[];Object.defineProperties(row,{"length":{value:{valueOf:function(){return {};},toString:function(){return "5";}}}});assert.sameValue(row.length,5);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.LengthOperand.Ordinary.shadowing_length
#print axioms JsProof.Test262.LengthOperand.Ordinary.inherited_length
#print axioms JsProof.Test262.LengthOperand.Ordinary.number_hint
#print axioms JsProof.Test262.LengthOperand.Ordinary.both_objects
#print axioms JsProof.Test262.LengthOperand.Ordinary.bad_fraction
#print axioms JsProof.Test262.LengthOperand.Ordinary.hex_units
#print axioms JsProof.Test262.LengthOperand.Ordinary.fallback_units

end JsProof.Test262.LengthOperand.Ordinary
