import Test262IteratorConsumer
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorConsumer.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorConsumer.lexAll s | return false
  return (IteratorConsumer.parse ts).isSome

theorem excluded_no_demand : admitted r#"const make=k=>Object.setPrototypeOf({next:()=>k,},Iterator.prototype);const echo=p=>p;assert.throws(TypeError,()=>make(false).map(echo));"# = false := by kernel_rfl
theorem excluded_wrong_arrow : admitted r#"const make=k=>Object.setPrototypeOf({next:()=>other,},Iterator.prototype);const echo=p=>p;assert.throws(TypeError,()=>make(true).map(echo).next());"# = false := by kernel_rfl
theorem excluded_wrong_field : admitted r#"class Source extends Iterator{constructor(q){super();this.value=q;}next(){return this.other;}}const join=(a,b)=>a+b;let item=new Source(true);assert.throws(TypeError,()=>item.reduce(join));"# = false := by kernel_rfl
theorem excluded_asi : admitted r#"class Source extends Iterator{constructor(q){super();this.value=q;}next(){return
this.value;}}const join=(a,b)=>a+b;let item=new Source(false);assert.throws(TypeError,()=>item.reduce(join));"# = false := by kernel_rfl
theorem excluded_no_super : admitted r#"class Source extends Iterator{constructor(q){this.value=q;}next(){return this.value;}}const join=(a,b)=>a+b;let item=new Source(null);assert.throws(TypeError,()=>item.reduce(join));"# = false := by kernel_rfl
theorem excluded_extra_call : admitted r#"const make=k=>Object.setPrototypeOf({next:()=>k,},Iterator.prototype);const echo=p=>p;assert.throws(TypeError,()=>make(0).map(echo).next());make(true);"# = false := by kernel_rfl
theorem excluded_wrong_method : admitted r#"class Source extends Iterator{constructor(q){super();this.value=q;}next(){return this.value;}}const join=(a,b)=>a+b;let item=new Source(1);assert.throws(TypeError,()=>item.map(join));"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const Object=k=>Object.setPrototypeOf({next:()=>k,},Iterator.prototype);const echo=p=>p;assert.throws(TypeError,()=>Object(7).map(echo).next());"# = false := by kernel_rfl
theorem excluded_wrong_argument : admitted r#"class Source extends Iterator{constructor(q){super();this.value=q;}next(){return this.value;}}const join=(a,b)=>a+b;let item=new Source(1);assert.throws(TypeError,()=>item.reduce(item));"# = false := by kernel_rfl
theorem excluded_arrow_line : admitted r#"const make=k
=>Object.setPrototypeOf({next:()=>k,},Iterator.prototype);const echo=p=>p;assert.throws(TypeError,()=>make(0).map(echo).next());"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorConsumer.Boundary.excluded_no_demand
#print axioms JsProof.Test262.IteratorConsumer.Boundary.excluded_wrong_arrow
#print axioms JsProof.Test262.IteratorConsumer.Boundary.excluded_wrong_field
#print axioms JsProof.Test262.IteratorConsumer.Boundary.excluded_asi
#print axioms JsProof.Test262.IteratorConsumer.Boundary.excluded_no_super
#print axioms JsProof.Test262.IteratorConsumer.Boundary.excluded_extra_call
#print axioms JsProof.Test262.IteratorConsumer.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.IteratorConsumer.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorConsumer.Boundary.excluded_wrong_argument
#print axioms JsProof.Test262.IteratorConsumer.Boundary.excluded_arrow_line

end JsProof.Test262.IteratorConsumer.Boundary
