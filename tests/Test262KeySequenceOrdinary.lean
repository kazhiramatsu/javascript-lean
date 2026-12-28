import Test262KeySequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.KeySequence.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := KeySequence.lexAll s | none
  let c ← KeySequence.parse ts
  return KeySequence.check c

theorem spaced_names : checked r#"var items=[7,,,9];Object.defineProperty(items,300,{value:4,enumerable:true});var list=Object.keys(items);var i;var value=0;for(i=0;i<2;i++){assert.sameValue(list[i],value.toString(),"position "+i);value+=3;}assert.sameValue(list.length,3);assert.sameValue(list[2],"300");"# = some true := by kernel_rfl
theorem saved_descriptor : checked r#"var input={first:5,second:7};var list=Object.keys(input);var data=Object.getOwnPropertyDescriptor(list,"0");list[0]="changed";assert.sameValue(list[0],"changed");assert.sameValue(data.value,"first");delete list[0];assert.sameValue(typeof list[0],"undefined");assert.sameValue(data.configurable,true);"# = some true := by kernel_rfl
theorem independent_function : checked r#"function compute(){} var list=Object.getOwnPropertyNames(compute);for(var k=0,n=list.length;k<n;k++){assert(!!compute.hasOwnProperty(list[k]));}"# = some true := by kernel_rfl
theorem string_indices : checked r#"var input=new String("az");input[-8]=-8;input[8]=8;var list=Object.keys(input);for(var k=0;k<list.length;k++){assert(input.hasOwnProperty(list[k]));}"# = some true := by kernel_rfl
theorem search_entries : checked r#"var input={first:5,second:7};var list=Object.keys(input);var data=Object.getOwnPropertyDescriptor(list,"0");var found=false;for(var k in list){if(input.hasOwnProperty(list[k])&&list[k]==="second"){found=true;}}assert(found);assert(data.hasOwnProperty("enumerable"));assert.sameValue(data.enumerable,true);"# = some true := by kernel_rfl
theorem own_change : checked r#"var input={first:5,second:7};var list=Object.keys(input);var earlier=(list.hasOwnProperty("0"));delete list[0];var later=(list.hasOwnProperty("0"));assert(earlier);assert.sameValue(later,false);"# = some true := by kernel_rfl
theorem fresh_slot : checked r#"var input={first:5,second:7};var list=Object.keys(input);var data=Object.getOwnPropertyDescriptor(list,"0");assert.sameValue(data.writable,true);assert.sameValue(data.configurable,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.KeySequence.Ordinary.spaced_names
#print axioms JsProof.Test262.KeySequence.Ordinary.saved_descriptor
#print axioms JsProof.Test262.KeySequence.Ordinary.independent_function
#print axioms JsProof.Test262.KeySequence.Ordinary.string_indices
#print axioms JsProof.Test262.KeySequence.Ordinary.search_entries
#print axioms JsProof.Test262.KeySequence.Ordinary.own_change
#print axioms JsProof.Test262.KeySequence.Ordinary.fresh_slot

end JsProof.Test262.KeySequence.Ordinary
