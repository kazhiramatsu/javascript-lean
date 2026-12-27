import Test262TypedArrayUpdate
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayUpdate.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem cells_two : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=1;a[1]=2;assert.sameValue(a[0],1);assert.sameValue(a[1],2);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem cells_clobber : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=1;a[1]=2;assert.sameValue(a[0],2);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem cells_literal : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{value:127}),true);assert.sameValue(a[0],127);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem cells_flags : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{enumerable:true,configurable:true}),true);assert.sameValue(a[0],0);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem cells_boolean : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[1]=true;assert.sameValue(a[1],1);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem cells_bigbool : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=true;a[1]=false;assert.sameValue(a[0],1n);assert.sameValue(a[1],0n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem cells_wrongtype : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make(2));a[1]=false;assert.sameValue(a[1],0);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem cells_proto : checked r#"let proto=TypedArray.prototype;let trap={set:function(){throw new Test262Error("no");}};Object.defineProperty(proto,"0",trap);testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=6;assert.sameValue(a[0],6);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem cells_proto_visible : checked r#"let proto=TypedArray.prototype;let trap={set:function(){throw new Test262Error("no");}};Object.defineProperty(proto,"0",trap);testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(Test262Error,function(){a[0]=8;});},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem cells_numeric_zero : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[-0]=11;assert.sameValue(a["0"],11);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem cells_text_zero : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a["-0"]=11;assert.sameValue(a[0],11);},null,null,["immutable"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayUpdate.Controls

#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_two
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_clobber
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_literal
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_flags
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_boolean
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_bigbool
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_wrongtype
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_proto
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_proto_visible
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_numeric_zero
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.cells_text_zero
