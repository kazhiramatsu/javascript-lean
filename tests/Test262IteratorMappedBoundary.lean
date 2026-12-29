import Test262IteratorMapped
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMapped.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorMapped.lexAll s | return false
  return (IteratorMapped.parse ts).isSome

theorem excluded_hidden : admitted r#"const it=[5,6,7].values();const z=it.map(x=>x);const y=it.map(x=>1);assert.sameValue(it.next().value,5);assert.sameValue(y.next().value,1);assert.sameValue(z.next().value,7);assert.sameValue(z.next().done,true);assert.sameValue(y.next().done,true);"# = false := by kernel_rfl
theorem excluded_bad_push : admitted r#"const xs=[2,5];const z=xs.values().map(n=>n*3);assert.sameValue(z.next().value,6);z.push(4);assert.sameValue(z.next().value,15);assert.sameValue(z.next().value,12);assert.sameValue(z.next().done,true);xs.push(8);assert.sameValue(z.next().done,true);"# = false := by kernel_rfl
theorem excluded_capture : admitted r#"const q=Object.setPrototypeOf({next:function(a){assert.sameValue(arguments.length,0);if(this.value<4)return {done:false,value:this.value++};return {done:true,value:undefined};},value:1,},Iterator.prototype);const z=q.map(v=>3*q).map(v=>2+v);assert.sameValue(z.next(9).value,5);assert.sameValue(z.next(10).value,8);assert.sameValue(z.next(11).value,11);assert.sameValue(z.next(0).done,true);assert.sameValue(z.next(3).done,true);"# = false := by kernel_rfl
theorem excluded_wrong_source : admitted r#"const xs=[2,5];const z=ys.values().map(n=>n*3);xs.push(9);assert.sameValue(z.next().value,6);assert.sameValue(z.next().value,15);assert.sameValue(z.next().done,true);"# = false := by kernel_rfl
theorem excluded_changed_body : admitted r#"const q=Object.setPrototypeOf({next:function(a){assert.sameValue(arguments.length,0);if(this.value<3)return {done:false,value:++this.value};return {done:true,value:undefined};},value:1,},Iterator.prototype);const z=q.map(r=>r);assert.sameValue(z.next(55).value,1);assert.sameValue(z.next(11).value,2);assert.sameValue(z.next(32).done,true);"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"const q=Object.setPrototypeOf({next:function(a){assert.sameValue(arguments.length,0);if(this.value<3)return {done:false,value:this.value
++};return {done:true,value:undefined};},value:1,},Iterator.prototype);const z=q.map(r=>r);assert.sameValue(z.next(55).value,1);assert.sameValue(z.next(11).value,2);assert.sameValue(z.next(32).done,true);"# = false := by kernel_rfl
theorem excluded_arity : admitted r#"const q=Object.setPrototypeOf({next:function(a){assert.sameValue(arguments.length,1);if(this.value<3)return {done:false,value:this.value++};return {done:true,value:undefined};},value:1,},Iterator.prototype);const z=q.map(r=>r);assert.sameValue(z.next(55).value,1);assert.sameValue(z.next(11).value,2);assert.sameValue(z.next(32).done,true);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"const xs=[2,5];const z=xs.values().map(n=>n*3);assert.sameValue(z.next().value,6);xs.push(4);assert.sameValue(z.next().value,15);assert.sameValue(z.next().value,12);assert.sameValue(z.next().done,true);xs.push(8);assert.sameValue(z.next().done,true);z.next();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorMapped.Boundary.excluded_hidden
#print axioms JsProof.Test262.IteratorMapped.Boundary.excluded_bad_push
#print axioms JsProof.Test262.IteratorMapped.Boundary.excluded_capture
#print axioms JsProof.Test262.IteratorMapped.Boundary.excluded_wrong_source
#print axioms JsProof.Test262.IteratorMapped.Boundary.excluded_changed_body
#print axioms JsProof.Test262.IteratorMapped.Boundary.excluded_newline
#print axioms JsProof.Test262.IteratorMapped.Boundary.excluded_arity
#print axioms JsProof.Test262.IteratorMapped.Boundary.excluded_trailing

end JsProof.Test262.IteratorMapped.Boundary
