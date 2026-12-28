import Test262KeySequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.KeySequence.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := KeySequence.lexAll s | none
  let c ← KeySequence.parse ts
  return KeySequence.check c

theorem live_descriptor : checked r#"var input={first:5,second:7};var list=Object.keys(input);var data=Object.getOwnPropertyDescriptor(list,"0");list[0]="changed";assert.sameValue(list[0],"changed");assert.sameValue(data.value,"changed");"# = some false := by kernel_rfl
theorem fresh_after_delete : checked r#"var input={first:5,second:7};var list=Object.keys(input);var earlier=(list.hasOwnProperty("0"));delete list[0];var later=(list.hasOwnProperty("0"));assert(earlier);assert.sameValue(later,true);"# = some false := by kernel_rfl
theorem bad_spacing : checked r#"var items=[7,,,9];Object.defineProperty(items,300,{value:4,enumerable:true});var list=Object.keys(items);var i;var value=0;for(i=0;i<2;i++){assert.sameValue(list[i],value.toString(),"position "+i);value+=2;}assert.sameValue(list.length,3);assert.sameValue(list[2],"300");"# = some false := by kernel_rfl
theorem mismatched_name : checked r#"var input={first:5,second:7};var list=Object.keys(input);var found=false;for(var k in list){if(input.hasOwnProperty(list[k])&&list[k]==="third"){found=true;}}assert(found);"# = some false := by kernel_rfl
theorem assume_hidden : checked r#"var input={first:5,second:7};var list=Object.keys(input);var data=Object.getOwnPropertyDescriptor(list,"0");assert.sameValue(data.enumerable,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.KeySequence.Wrong.live_descriptor
#print axioms JsProof.Test262.KeySequence.Wrong.fresh_after_delete
#print axioms JsProof.Test262.KeySequence.Wrong.bad_spacing
#print axioms JsProof.Test262.KeySequence.Wrong.mismatched_name
#print axioms JsProof.Test262.KeySequence.Wrong.assume_hidden

end JsProof.Test262.KeySequence.Wrong
