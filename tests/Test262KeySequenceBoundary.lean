import Test262KeySequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.KeySequence.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := KeySequence.lexAll s | return false
  return (KeySequence.parse ts).isSome

theorem excluded_shadowed_before : admitted r#"var input={first:5,second:7};var list=Object.keys(input);var list=(list.hasOwnProperty("0"));delete list[0];var later=(list.hasOwnProperty("0"));assert(earlier);assert.sameValue(later,false);"# = false := by kernel_rfl
theorem excluded_split_operator : admitted r#"var items=[7,,,9];Object.defineProperty(items,300,{value:4,enumerable:true});var list=Object.keys(items);var i;var value=0;for(i=0;i<=2;i++){assert.sameValue(list[i],value.toString(),"position "+i);value+=3;}assert.sameValue(list.length,3);assert.sameValue(list[2],"300");"# = false := by kernel_rfl
theorem excluded_switched_owner : admitted r#"var input=new String("az");input[-8]=-8;input[8]=8;var list=Object.keys(input);for(var k=0;k<list.length;k++){assert(list.hasOwnProperty(list[k]));}"# = false := by kernel_rfl
theorem excluded_frozen_bound : admitted r#"function compute(){} var list=Object.getOwnPropertyNames(compute);for(var k=0,n=list.length;k<list.length;k++){assert(!!compute.hasOwnProperty(list[k]));}"# = false := by kernel_rfl
theorem excluded_wrong_array : admitted r#"var input={first:5,second:7};var list=Object.keys(input);var found=false;for(var k in list){if(input.hasOwnProperty(input[k])&&input[k]==="second"){found=true;}}assert(found);"# = false := by kernel_rfl
theorem excluded_wrong_argument : admitted r#"var input={first:5,second:7};var list=Object.keys(input);var found=false;for(var k in list){if(input.hasOwnProperty(list[k])&&list[x]==="second"){found=true;}}assert(found);"# = false := by kernel_rfl
theorem excluded_repeated_alias : admitted r#"var input={first:5,second:7};var list=Object.keys(input);var data=Object.getOwnPropertyDescriptor(list,"0");var data=Object.getOwnPropertyDescriptor(list,"0");list[0]="changed";assert.sameValue(list[0],"changed");assert.sameValue(data.value,"first");"# = false := by kernel_rfl
theorem excluded_wrong_target : admitted r#"var input={first:5,second:7};var list=Object.keys(input);var data=Object.getOwnPropertyDescriptor(input,"0");list[0]="changed";assert.sameValue(list[0],"changed");assert.sameValue(data.value,"first");"# = false := by kernel_rfl
theorem excluded_incomplete : admitted r#"var input={first:5,second:7};var list=Object.keys(input);var data=Object.getOwnPropertyDescriptor(list,"0");"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var input={first:5,second:7};var list=Object.keys(input);var data=Object.getOwnPropertyDescriptor(list,"0");list[0]="changed";assert.sameValue(list[0],"changed");assert.sameValue(data.value,"first");erase();"# = false := by kernel_rfl

#print axioms JsProof.Test262.KeySequence.Boundary.excluded_shadowed_before
#print axioms JsProof.Test262.KeySequence.Boundary.excluded_split_operator
#print axioms JsProof.Test262.KeySequence.Boundary.excluded_switched_owner
#print axioms JsProof.Test262.KeySequence.Boundary.excluded_frozen_bound
#print axioms JsProof.Test262.KeySequence.Boundary.excluded_wrong_array
#print axioms JsProof.Test262.KeySequence.Boundary.excluded_wrong_argument
#print axioms JsProof.Test262.KeySequence.Boundary.excluded_repeated_alias
#print axioms JsProof.Test262.KeySequence.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.KeySequence.Boundary.excluded_incomplete
#print axioms JsProof.Test262.KeySequence.Boundary.excluded_trailing

end JsProof.Test262.KeySequence.Boundary
