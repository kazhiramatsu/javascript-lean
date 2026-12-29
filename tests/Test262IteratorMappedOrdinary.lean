import Test262IteratorMapped
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMapped.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorMapped.lexAll s | none
  let c ← IteratorMapped.parse ts
  return IteratorMapped.check c

theorem formula : checked r#"const q=Object.setPrototypeOf({next:function(a){assert.sameValue(arguments.length,0);if(this.value<4)return {done:false,value:this.value++};return {done:true,value:undefined};},value:1,},Iterator.prototype);const z=q.map(v=>3*v).map(v=>2+v);assert.sameValue(z.next(9).value,5);assert.sameValue(z.next(10).value,8);assert.sameValue(z.next(11).value,11);assert.sameValue(z.next(0).done,true);assert.sameValue(z.next(3).done,true);"# = some true := by kernel_rfl
theorem independent : checked r#"const xs=[2,5];const z=[2,5].values().map(n=>n*3);xs.push(9);assert.sameValue(z.next().value,6);assert.sameValue(z.next().value,15);assert.sameValue(z.next().done,true);"# = some true := by kernel_rfl
theorem growing : checked r#"const xs=[2,5];const z=xs.values().map(n=>n*3);assert.sameValue(z.next().value,6);xs.push(4);assert.sameValue(z.next().value,15);assert.sameValue(z.next().value,12);assert.sameValue(z.next().done,true);xs.push(8);assert.sameValue(z.next().done,true);"# = some true := by kernel_rfl
theorem shared : checked r#"const it=[5,6,7].values();const z=it.map(x=>x);const y=it.map(x=>1);assert.sameValue(z.next().value,5);assert.sameValue(y.next().value,1);assert.sameValue(z.next().value,7);assert.sameValue(z.next().done,true);assert.sameValue(y.next().done,true);"# = some true := by kernel_rfl
theorem without_argument : checked r#"const q=Object.setPrototypeOf({next:function(a){assert.sameValue(arguments.length,0);if(this.value<3)return {done:false,value:this.value++};return {done:true,value:undefined};},value:1,},Iterator.prototype);const z=q.map(r=>r);assert.sameValue(z.next(55).value,1);assert.sameValue(z.next(11).value,2);assert.sameValue(z.next(32).done,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorMapped.Ordinary.formula
#print axioms JsProof.Test262.IteratorMapped.Ordinary.independent
#print axioms JsProof.Test262.IteratorMapped.Ordinary.growing
#print axioms JsProof.Test262.IteratorMapped.Ordinary.shared
#print axioms JsProof.Test262.IteratorMapped.Ordinary.without_argument

end JsProof.Test262.IteratorMapped.Ordinary
