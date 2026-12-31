import Test262FunctionComputedName
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionComputedName.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionComputedName.lexAll s | none
  let c ← FunctionComputedName.parse ts
  return FunctionComputedName.check c

theorem class_name : checked r#"var obj={['k22']:class C{},};
assert.sameValue(obj.k22.name,'C');
let dummy=class {
['k7']=async ()=>{};
};
let dum=new dummy();
assert.sameValue(dum.k7.name,'k7');"# = some true := by kernel_rfl
theorem num_getter : checked r#"var obj={[7]:async function*(){},};
assert.sameValue(obj[7].name,'7');
let dummy=class {
get [1](){}
};
let dum=new dummy();
assert.sameValue(Object.getOwnPropertyDescriptor(dummy.prototype,'1').get.name,'get 1');"# = some true := by kernel_rfl
theorem setter_name : checked r#"var obj={set ['k4'](x){},};
assert.sameValue(Object.getOwnPropertyDescriptor(obj,'k4').set.name,'set k4');
let dummy=class {
async * ['k3'](){}
};
let dum=new dummy();
assert.sameValue(dum.k3.name,'k3');"# = some true := by kernel_rfl
theorem field : checked r#"var obj={[5]:function F(){},};
assert.sameValue(obj[5].name,'F');
let dummy=class {
[6]=()=>{}
[7]=async ()=>{};
};
let dum=new dummy();
assert.sameValue(dum[6].name,'6');
assert.sameValue(dum[7].name,'7');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionComputedName.Ordinary.class_name
#print axioms JsProof.Test262.FunctionComputedName.Ordinary.num_getter
#print axioms JsProof.Test262.FunctionComputedName.Ordinary.setter_name
#print axioms JsProof.Test262.FunctionComputedName.Ordinary.field

end JsProof.Test262.FunctionComputedName.Ordinary
