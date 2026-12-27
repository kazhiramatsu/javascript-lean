import Test262TypedArrayUpdateDetach
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayUpdateDetach.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem inside_set : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem inside_assign_before : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],4);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem inside_set_marker : checked r#"testWithBigIntTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4n;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem inside_marker : checked r#"testWithBigIntTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4n;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,false);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem inside_missing : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,8,{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem inside_negative : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,"-0",{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem inside_bad_index : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const d={value:{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4;}}};assert.sameValue(Reflect.defineProperty(a,8,d),true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem inside_definition : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);const d={value:{valueOf(){$DETACHBUFFER(a.buffer);return 4;}}};assert.sameValue(Reflect.defineProperty(a,0,d),true);assert.sameValue(a[0],undefined);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem inside_desc_marker : checked r#"testWithBigIntTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const d={value:{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4n;}}};assert.sameValue(Reflect.defineProperty(a,0,d),true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem inside_false : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const d={value:{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4;}}};assert.sameValue(Reflect.defineProperty(a,0,d),false);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem inside_recheck : checked r#"testWithBigIntTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const d={value:{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4n;}}};assert.sameValue(Reflect.defineProperty(a,0,d),true);assert.sameValue(a[0],4n);assert.sameValue(mark,true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem inside_negative_zero : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);const d={value:{valueOf(){$DETACHBUFFER(a.buffer);return 4;}}};assert.sameValue(Reflect.defineProperty(a,"-0",d),true);assert.sameValue(a[0],undefined);},null,["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayUpdateDetach.Controls

#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_set
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_assign_before
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_set_marker
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_marker
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_missing
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_negative
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_bad_index
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_definition
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_desc_marker
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_false
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_recheck
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.inside_negative_zero
