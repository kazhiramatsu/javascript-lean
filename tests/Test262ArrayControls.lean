import Test262Array
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrayScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem call_holes : checked r#"var x=Array(2); assert.sameValue(x.length,2); assert.sameValue(x.hasOwnProperty("0"),false);"# = some true := by kernel_rfl

theorem not_initializer : checked r#"var x=Array(2); assert.sameValue(x[0],2);"# = some false := by kernel_rfl

theorem single_box : checked r#"var obj=new Number(2); var x=new Array(obj); assert.sameValue(x[0],obj); assert.sameValue(x.length,1);"# = some true := by kernel_rfl

theorem not_same_box : checked r#"var x=new Array(new Number(2)); assert.sameValue(x[0],new Number(2));"# = some false := by kernel_rfl

theorem multiple : checked r#"var x=new Array(1,2,undefined); assert.sameValue(x.length,3); assert.sameValue(x.hasOwnProperty("2"),true);"# = some true := by kernel_rfl

theorem elisions : checked r#"var x=[,undefined,,]; assert.sameValue(x.length,3);
assert.sameValue(x.hasOwnProperty("0"),false); assert.sameValue(x.hasOwnProperty("1"),true);
assert.sameValue(x.hasOwnProperty("2"),false);"# = some true := by kernel_rfl

theorem trailing_comma : checked r#"assert.sameValue([8,].length,2);"# = some false := by kernel_rfl

theorem signed_length : checked r#"var x=new Array(-0); assert.sameValue(x.length,0);"# = some true := by kernel_rfl

theorem not_signed_length : checked r#"assert.sameValue(Array(-0).length,-0);"# = some false := by kernel_rfl

theorem positive_signed_key : checked r#"var x=[]; x[-0]=8; assert.sameValue(x.length,1); assert.sameValue(x[0],8);"# = some true := by kernel_rfl

theorem text_minus_zero : checked r#"var x=[]; x["-0"]=8; assert.sameValue(x.length,0); assert.sameValue(x[-0],undefined);"# = some true := by kernel_rfl

theorem fraction_key : checked r#"var x=[]; x[new Number(1.1)]=8; assert.sameValue(x["1.1"],8); assert.sameValue(x.length,0);"# = some true := by kernel_rfl

theorem largest : checked r#"var x=[]; x[4294967294]=4; assert.sameValue(x.length,4294967295);
x.length=1; assert.sameValue(x[4294967294],undefined);"# = some true := by kernel_rfl

theorem named_max : checked r#"var x=[1]; x[4294967295]=9; assert.sameValue(x.length,1); assert.sameValue(x["4294967295"],9);"# = some true := by kernel_rfl

theorem inherit : checked r#"Array.prototype[1]=9; var x=[0,1,2]; x.length=1;
assert.sameValue(x.hasOwnProperty("1"),false); assert.sameValue(x[1],9);"# = some true := by kernel_rfl

theorem not_own : checked r#"Array.prototype[1]=9; var x=Array(2); assert.sameValue(x.hasOwnProperty("1"),true);"# = some false := by kernel_rfl

theorem function_proto : checked r#"Function.prototype.myproperty=7; assert.sameValue(Array.myproperty,7);
assert.sameValue(Object.getPrototypeOf(Array),Function.prototype);"# = some true := by kernel_rfl

theorem proto_tag : checked r#"Array.prototype.toString=Object.prototype.toString; var x=Array(); assert.sameValue(x.toString(),"[object Array]");"# = some true := by kernel_rfl

theorem wrong_tag : checked r#"Function.prototype.toString=Object.prototype.toString; assert.sameValue(Array.toString(),"[object Array]");"# = some false := by kernel_rfl

theorem too_big : checked r#"assert.throws(RangeError,function(){new Array(4294967296);});"# = some true := by kernel_rfl

theorem bad_length : checked r#"var x=[1]; assert.throws(RangeError,function(){x.length=NaN;}); assert.sameValue(x.length,1);"# = some true := by kernel_rfl

theorem bad_finite : checked r#"assert.throws(RangeError,function(){[].length=1.5;});"# = some true := by kernel_rfl

theorem negative : checked r#"assert.throws(RangeError,function(){new Array(-1);});"# = some true := by kernel_rfl

theorem no_throw : checked r#"assert.throws(RangeError,function(){new Array(4294967295);});"# = some false := by kernel_rfl

theorem wrapped : checked r#"var x=[1,2]; x.length=new String("1"); assert.sameValue(x[1],undefined); x.length=true; assert.sameValue(x.length,1);"# = some true := by kernel_rfl

theorem bad_catch : checked r#"try {new Array(-1); throw new Test262Error("failure"+(new Array(-1)));}
catch (e) {assert.sameValue(e instanceof RangeError,false);}"# = some false := by kernel_rfl

theorem caught : checked r#"try {var x=[]; x.length=Number.NEGATIVE_INFINITY; throw new Test262Error("failure"+(x.length));}
catch (e) {assert.sameValue(e instanceof RangeError,true);} assert.sameValue(x.length,0);"# = some true := by kernel_rfl

theorem not_cast : checked r#"assert.throws(RangeError,function(){new Array(new Number(-1));});"# = some false := by kernel_rfl

theorem strict_nan : checked r#"var x=[NaN]; if(x[0] !== NaN){throw new Test262Error("not equal"+(x[0]));}"# = some false := by kernel_rfl

theorem same_nan : checked r#"var x=[NaN]; assert.sameValue(x[0],NaN);"# = some true := by kernel_rfl

theorem strict_zero : checked r#"var x=[-0]; if(x[0] !== 0){throw new Test262Error("not equal"+(x[0]));}"# = some true := by kernel_rfl

theorem same_zero : checked r#"var x=[-0]; assert.sameValue(x[0],0);"# = some false := by kernel_rfl

end JsProof.Test262.ArrayScripts.Controls

#print axioms JsProof.Test262.ArrayScripts.Controls.call_holes
#print axioms JsProof.Test262.ArrayScripts.Controls.not_initializer
#print axioms JsProof.Test262.ArrayScripts.Controls.single_box
#print axioms JsProof.Test262.ArrayScripts.Controls.not_same_box
#print axioms JsProof.Test262.ArrayScripts.Controls.multiple
#print axioms JsProof.Test262.ArrayScripts.Controls.elisions
#print axioms JsProof.Test262.ArrayScripts.Controls.trailing_comma
#print axioms JsProof.Test262.ArrayScripts.Controls.signed_length
#print axioms JsProof.Test262.ArrayScripts.Controls.not_signed_length
#print axioms JsProof.Test262.ArrayScripts.Controls.positive_signed_key
#print axioms JsProof.Test262.ArrayScripts.Controls.text_minus_zero
#print axioms JsProof.Test262.ArrayScripts.Controls.fraction_key
#print axioms JsProof.Test262.ArrayScripts.Controls.largest
#print axioms JsProof.Test262.ArrayScripts.Controls.named_max
#print axioms JsProof.Test262.ArrayScripts.Controls.inherit
#print axioms JsProof.Test262.ArrayScripts.Controls.not_own
#print axioms JsProof.Test262.ArrayScripts.Controls.function_proto
#print axioms JsProof.Test262.ArrayScripts.Controls.proto_tag
#print axioms JsProof.Test262.ArrayScripts.Controls.wrong_tag
#print axioms JsProof.Test262.ArrayScripts.Controls.too_big
#print axioms JsProof.Test262.ArrayScripts.Controls.bad_length
#print axioms JsProof.Test262.ArrayScripts.Controls.bad_finite
#print axioms JsProof.Test262.ArrayScripts.Controls.negative
#print axioms JsProof.Test262.ArrayScripts.Controls.no_throw
#print axioms JsProof.Test262.ArrayScripts.Controls.wrapped
#print axioms JsProof.Test262.ArrayScripts.Controls.bad_catch
#print axioms JsProof.Test262.ArrayScripts.Controls.caught
#print axioms JsProof.Test262.ArrayScripts.Controls.not_cast
#print axioms JsProof.Test262.ArrayScripts.Controls.strict_nan
#print axioms JsProof.Test262.ArrayScripts.Controls.same_nan
#print axioms JsProof.Test262.ArrayScripts.Controls.strict_zero
#print axioms JsProof.Test262.ArrayScripts.Controls.same_zero
