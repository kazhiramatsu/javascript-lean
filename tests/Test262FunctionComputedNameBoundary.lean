import Test262FunctionComputedName
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionComputedName.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionComputedName.lexAll s | return false
  return (FunctionComputedName.parse ts).isSome

theorem excluded_after_async : admitted r#"var obj={[7]:async
function*(){},};
assert.sameValue(obj[7].name,'7');
let dummy=class {
get [1](){}
};
let dum=new dummy();
assert.sameValue(Object.getOwnPropertyDescriptor(dummy.prototype,'1').get.name,'get 1');"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"var obj={['k22']:class C{},};
assert.sameValue(obj.k22.name,'C');
let dummy=class {
['k7']=async ()
=>{};
};
let dum=new dummy();
assert.sameValue(dum.k7.name,'k7');"# = false := by kernel_rfl
theorem excluded_field_end : admitted r#"var obj={[5]:function F(){},};
assert.sameValue(obj[5].name,'F');
let dummy=class {
[6]=()=>{} [7]=async ()=>{};
};
let dum=new dummy();
assert.sameValue(dum[6].name,'6');
assert.sameValue(dum[7].name,'7');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"let Object;var obj={set ['k4'](x){},};
assert.sameValue(Object.getOwnPropertyDescriptor(obj,'k4').set.name,'set k4');
let dummy=class {
async * ['k3'](){}
};
let dum=new dummy();
assert.sameValue(dum.k3.name,'k3');"# = false := by kernel_rfl
theorem excluded_get_param : admitted r#"var obj={[7]:async function*(){},};
assert.sameValue(obj[7].name,'7');
let dummy=class {
get [1](x){}
};
let dum=new dummy();
assert.sameValue(Object.getOwnPropertyDescriptor(dummy.prototype,'1').get.name,'get 1');"# = false := by kernel_rfl
theorem excluded_descriptor : admitted r#"var obj={set ['k4'](x){},};
assert.sameValue(Object.getOwnPropertyDescriptor(obj,'k4').value.name,'set k4');
let dummy=class {
async * ['k3'](){}
};
let dum=new dummy();
assert.sameValue(dum.k3.name,'k3');"# = false := by kernel_rfl
theorem excluded_invoke : admitted r#"var obj={set ['k4'](x){},};
assert.sameValue(Object.getOwnPropertyDescriptor(obj,'k4').set.name,'set k4');
let dummy=class {
async * ['k3'](){}
};
let dum=new dummy();
assert.sameValue(dum.k3().name,'k3');"# = false := by kernel_rfl
theorem excluded_effect : admitted r#"var obj={[key()]:class C{},};
assert.sameValue(obj.k22.name,'C');
let dummy=class {
['k7']=async ()=>{};
};
let dum=new dummy();
assert.sameValue(dum.k7.name,'k7');"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var obj={[5]:function F(){},};
assert.sameValue(obj[5].name,'F');
let dummy=class {
[6]=()=>{}
[7]=async ()=>{};
};
let dum=new dummy();
assert.sameValue(dum[6].name,'6');
assert.sameValue(dum[7].name,'7');;foo();"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionComputedName.Boundary.excluded_after_async
#print axioms JsProof.Test262.FunctionComputedName.Boundary.excluded_arrow
#print axioms JsProof.Test262.FunctionComputedName.Boundary.excluded_field_end
#print axioms JsProof.Test262.FunctionComputedName.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionComputedName.Boundary.excluded_get_param
#print axioms JsProof.Test262.FunctionComputedName.Boundary.excluded_descriptor
#print axioms JsProof.Test262.FunctionComputedName.Boundary.excluded_invoke
#print axioms JsProof.Test262.FunctionComputedName.Boundary.excluded_effect
#print axioms JsProof.Test262.FunctionComputedName.Boundary.excluded_tail

end JsProof.Test262.FunctionComputedName.Boundary
