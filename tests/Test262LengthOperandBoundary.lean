import Test262LengthOperand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.LengthOperand.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := LengthOperand.lexAll s | return false
  return (LengthOperand.parse ts).isSome

theorem excluded_invalid_digit : admitted r#"var cells=[];Object.defineProperty(cells,"length",{value:"0x23"});assert.sameValue(cells.length,0x2H);"# = false := by kernel_rfl
theorem excluded_wrong_name : admitted r#"var cells=[];Object.defineProperty(cells,"length",{value:"0x23"});assert.sameValue(row.length,0x23);"# = false := by kernel_rfl
theorem excluded_adjacent : admitted r#"var cells=[];Object.defineProperty(cells,"length",{value:"0x23"});assert.sameValue(cells.length,0 x23);"# = false := by kernel_rfl
theorem excluded_unknown_child : admitted r#"var list=[];var a=false;var b=false;var base={value:{valueOf:function(){a=true;return 7;}}};var Link=function(){};Link.prototype=base;var portion=new Other();Object.defineProperty(portion,"value",{value:{toString:function(){b=true;return "6";}}});Object.defineProperties(list,{length:portion});assert(b);"# = false := by kernel_rfl
theorem excluded_missing_flag : admitted r#"var row=[]; assert.throws(RangeError,function(){Object.defineProperty(row,"length",{value:{valueOf:function(){marked=true;return "3.75";}}});});"# = false := by kernel_rfl
theorem excluded_duplicate_name : admitted r#"var result=[];var late=false;var late=false;var key={toString:function(){late=true;return "3";},valueOf:function(){early=true;return 12;}};Object.defineProperty(result,"length",{value:key});assert(late);"# = false := by kernel_rfl
theorem excluded_unknown_alias : admitted r#"var list=[];var a=false;var b=false;var base={value:{valueOf:function(){a=true;return 7;}}};var Link=function(){};Link.prototype=base;var portion=new Link();Object.defineProperties(list,{length:unknown});assert(a);"# = false := by kernel_rfl
theorem excluded_wrong_label : admitted r#"var list=[];var a=false;var b=false;var base={value:{valueOf:function(){a=true;return 7;}}};var Link=function(){};Link.prototype=base;var portion=new Link();Object.defineProperties(list,{value:portion});assert(b);"# = false := by kernel_rfl
theorem excluded_shadowed_base : admitted r#"var list=[];var a=false;var b=false;var base={value:{valueOf:function(){a=true;return 7;}}};var Object=function(){};Object.prototype=base;var portion=new Object();Object.defineProperties(list,{length:portion});assert(a);"# = false := by kernel_rfl
theorem excluded_return_newline : admitted r#"var result=[];var early=false;var late=false;var key={toString:function(){late=true;return "3";},valueOf:function(){early=true;return
12;}};Object.defineProperty(result,"length",{value:key});assert(early);"# = false := by kernel_rfl
theorem excluded_two_keys : admitted r#"var list=[];var a=false;var b=false;var base={value:{valueOf:function(){a=true;return 7;}}};var Link=function(){};Link.prototype=base;var portion=new Link();Object.defineProperties(list,{length:portion,0:{value:1}});assert(a);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var row=[]; var marked=false;assert.throws(RangeError,function(){Object.defineProperty(row,"length",{value:{valueOf:function(){marked=true;return "3.75";}}});});new Error();"# = false := by kernel_rfl

#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_invalid_digit
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_adjacent
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_unknown_child
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_missing_flag
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_duplicate_name
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_unknown_alias
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_wrong_label
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_shadowed_base
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_return_newline
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_two_keys
#print axioms JsProof.Test262.LengthOperand.Boundary.excluded_trailing

end JsProof.Test262.LengthOperand.Boundary
