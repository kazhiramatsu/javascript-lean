import Test262Literal
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem empty : checked r#"var a=[];assert.sameValue(a.length,0);"# = some true := by kernel_rfl

theorem empty_wrong : checked r#"var a=[];assert.sameValue(a.length,1);"# = some false := by kernel_rfl

theorem single_hole : checked r#"var a=[,];assert.sameValue(a.length,1);assert.sameValue(a.hasOwnProperty("0"),false);"# = some true := by kernel_rfl

theorem single_hole_wrong : checked r#"var a=[,];assert.sameValue(a.hasOwnProperty("0"),true);"# = some false := by kernel_rfl

theorem trailing_comma : checked r#"var a=[3,];assert.sameValue(a.length,1);assert.sameValue(a.hasOwnProperty("0"),true);"# = some true := by kernel_rfl

theorem trailing_comma_wrong : checked r#"var a=[3,];assert.sameValue(a.length,2);"# = some false := by kernel_rfl

theorem trailing_hole : checked r#"var a=[4,,];assert.sameValue(a.length,2);assert.sameValue(a[1],undefined);assert.sameValue(a.hasOwnProperty("1"),false);"# = some true := by kernel_rfl

theorem trailing_hole_wrong : checked r#"var a=[4,,];assert.sameValue(a.hasOwnProperty("1"),true);"# = some false := by kernel_rfl

theorem undefined : checked r#"var a=[undefined];assert.sameValue(a.hasOwnProperty("0"),true);assert.sameValue(a[0],undefined);"# = some true := by kernel_rfl

theorem undefined_wrong : checked r#"var a=[undefined];assert.sameValue(a.hasOwnProperty("0"),false);"# = some false := by kernel_rfl

theorem nested : checked r#"var a=[,[4,[5,,],6]];assert.sameValue(a[1][1][0],5);assert.sameValue(a[1][1].length,2);"# = some true := by kernel_rfl

theorem nested_wrong : checked r#"var a=[,[4,[5,,],6]];assert.sameValue(a[1][1].length,1);"# = some false := by kernel_rfl

theorem sibling_identity : checked r#"var a=[[3],[3]];assert.notSameValue(a[0],a[1]);"# = some true := by kernel_rfl

theorem sibling_identity_wrong : checked r#"var a=[[3],[3]];assert.sameValue(a[0],a[1]);"# = some false := by kernel_rfl

theorem retained_alias : checked r#"var a=[[1],[2]];var subarray=a[1];var a=[4,5];assert.sameValue(subarray[0],2);"# = some true := by kernel_rfl

theorem retained_alias_wrong : checked r#"var a=[[1],[2]];var subarray=a[1];var a=[4,5];assert.sameValue(subarray[0],5);"# = some false := by kernel_rfl

theorem rebound : checked r#"var array=[[1],[2]];var a=array[0];var a=array[1];assert.sameValue(a,array[1]);"# = some true := by kernel_rfl

theorem rebound_wrong : checked r#"var array=[[1],[2]];var a=array[0];var a=array[1];assert.sameValue(a,array[0]);"# = some false := by kernel_rfl

theorem inherited : checked r#"var a=[,,];Object.defineProperty(Array.prototype,"1",{value:19,writable:false,configurable:true});assert.sameValue(a[1],19);assert.sameValue(a.hasOwnProperty("1"),false);"# = some true := by kernel_rfl

theorem inherited_wrong : checked r#"var a=[,,];Object.defineProperty(Array.prototype,"1",{value:19,writable:false,configurable:true});assert.sameValue(a[1],undefined);"# = some false := by kernel_rfl

theorem own_data : checked r#"Object.defineProperty(Array.prototype,"0",{value:19,writable:false,configurable:true});var a=[27];assert.sameValue(a[0],27);assert.sameValue(a.hasOwnProperty("0"),true);assert.sameValue(Array.prototype[0],19);"# = some true := by kernel_rfl

theorem own_data_wrong : checked r#"Object.defineProperty(Array.prototype,"0",{value:19,writable:false,configurable:true});var a=[27];assert.sameValue(a[0],19);"# = some false := by kernel_rfl

theorem own_undefined : checked r#"Object.defineProperty(Array.prototype,"0",{value:19,writable:false,configurable:true});var a=[undefined];assert.sameValue(a[0],undefined);assert.sameValue(a.hasOwnProperty("0"),true);"# = some true := by kernel_rfl

theorem own_undefined_wrong : checked r#"Object.defineProperty(Array.prototype,"0",{value:19,writable:false,configurable:true});var a=[undefined];assert.sameValue(a[0],19);"# = some false := by kernel_rfl

theorem prototype_length : checked r#"Object.defineProperty(Array.prototype,"3",{value:9,writable:false,configurable:true});var a=[,];assert.sameValue(Array.prototype.length,4);assert.sameValue(a.length,1);assert.sameValue(a[3],9);"# = some true := by kernel_rfl

theorem prototype_length_wrong : checked r#"Object.defineProperty(Array.prototype,"3",{value:9,writable:false,configurable:true});var a=[,];assert.sameValue(a.length,4);"# = some false := by kernel_rfl

theorem signed_zero : checked r#"var a=[-0];assert.sameValue(a[0],-0);"# = some true := by kernel_rfl

theorem signed_zero_wrong : checked r#"var a=[-0];assert.sameValue(a[0],0);"# = some false := by kernel_rfl

theorem guard : checked r#"var a=[-0];if(a[0]!==0){throw new Test262Error("bad");}"# = some true := by kernel_rfl

theorem guard_wrong : checked r#"var a=[-0];if(a[0]!==1){throw new Test262Error("bad");}"# = some false := by kernel_rfl

theorem prototype_method : checked r#"var a=[[]];assert.sameValue(a[0].toString,Array.prototype.toString);"# = some true := by kernel_rfl

theorem prototype_method_wrong : checked r#"var a=[[]];assert.notSameValue(a[0].toString,Array.prototype.toString);"# = some false := by kernel_rfl

end JsProof.Test262.LiteralScripts.Controls

#print axioms JsProof.Test262.LiteralScripts.Controls.empty
#print axioms JsProof.Test262.LiteralScripts.Controls.empty_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.single_hole
#print axioms JsProof.Test262.LiteralScripts.Controls.single_hole_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.trailing_comma
#print axioms JsProof.Test262.LiteralScripts.Controls.trailing_comma_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.trailing_hole
#print axioms JsProof.Test262.LiteralScripts.Controls.trailing_hole_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.undefined
#print axioms JsProof.Test262.LiteralScripts.Controls.undefined_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.nested
#print axioms JsProof.Test262.LiteralScripts.Controls.nested_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.sibling_identity
#print axioms JsProof.Test262.LiteralScripts.Controls.sibling_identity_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.retained_alias
#print axioms JsProof.Test262.LiteralScripts.Controls.retained_alias_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.rebound
#print axioms JsProof.Test262.LiteralScripts.Controls.rebound_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.inherited
#print axioms JsProof.Test262.LiteralScripts.Controls.inherited_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.own_data
#print axioms JsProof.Test262.LiteralScripts.Controls.own_data_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.own_undefined
#print axioms JsProof.Test262.LiteralScripts.Controls.own_undefined_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.prototype_length
#print axioms JsProof.Test262.LiteralScripts.Controls.prototype_length_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.signed_zero
#print axioms JsProof.Test262.LiteralScripts.Controls.signed_zero_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.guard
#print axioms JsProof.Test262.LiteralScripts.Controls.guard_wrong
#print axioms JsProof.Test262.LiteralScripts.Controls.prototype_method
#print axioms JsProof.Test262.LiteralScripts.Controls.prototype_method_wrong
