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

theorem desc_fresh : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const old=Object.getOwnPropertyDescriptor(a,0);a[0]=14;assert.sameValue(old.value,0);assert.sameValue(a[0],14);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem desc_stale : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const old=Object.getOwnPropertyDescriptor(a,0);a[0]=14;assert.sameValue(old.value,14);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem desc_restore : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=9;const old=Object.getOwnPropertyDescriptor(a,0);a[0]=13;assert.sameValue(Reflect.defineProperty(a,0,old),true);assert.sameValue(a[0],9);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem desc_foreign_cell : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make([4n,5n]));const old=Object.getOwnPropertyDescriptor(a,0);assert.sameValue(Reflect.defineProperty(a,1,old),true);assert.sameValue(a[1],4n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem desc_exposed : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=18;const old=Object.getOwnPropertyDescriptor(a,0);assert.sameValue(old.configurable,true);assert.sameValue(old.writable,true);assert.sameValue(old.enumerable,true);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem desc_wrongflag : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=5;const old=Object.getOwnPropertyDescriptor(a,0);assert.sameValue(old.configurable,false);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem desc_badindex : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const old=Object.getOwnPropertyDescriptor(a,0);assert.throws(TypeError,function(){Object.defineProperty(a,2,old);});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem desc_expect_reject : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const old=Object.getOwnPropertyDescriptor(a,0);assert.sameValue(Reflect.defineProperty(a,2,old),true);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem desc_empty : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make([6]));assert.sameValue(Reflect.defineProperty(a,0,{}),true);assert.sameValue(a[0],6);},null,null,["immutable"]);"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayUpdate.Controls

#print axioms JsProof.Test262.TypedArrayUpdate.Controls.desc_fresh
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.desc_stale
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.desc_restore
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.desc_foreign_cell
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.desc_exposed
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.desc_wrongflag
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.desc_badindex
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.desc_expect_reject
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.desc_empty
