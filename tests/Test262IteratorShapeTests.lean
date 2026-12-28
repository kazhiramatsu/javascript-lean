import Test262IteratorShape
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.IteratorShape.readPrototype_ok
#print axioms JsProof.Test262.IteratorShape.instance_path
#print axioms JsProof.Test262.IteratorShape.prototype_iff
#print axioms JsProof.Test262.IteratorShape.all_methods
#print axioms JsProof.Test262.IteratorShape.derived_iff
#print axioms JsProof.Test262.IteratorShape.active_function
#print axioms JsProof.Test262.IteratorShape.fresh
#print axioms JsProof.Test262.IteratorShape.instance_iff
#print axioms JsProof.Test262.IteratorShape.inherited
#print axioms JsProof.Test262.IteratorShape.reject_iff
#print axioms JsProof.Test262.IteratorShape.attempt_iff
#print axioms JsProof.Test262.IteratorShape.created
#print axioms JsProof.Test262.IteratorShape.result_iff
#print axioms JsProof.Test262.IteratorShape.ResultIsIterator.parent
#print axioms JsProof.Test262.IteratorShape.update_iff
#print axioms JsProof.Test262.IteratorShape.base_iff
#print axioms JsProof.Test262.IteratorShape.declared_iff
#print axioms JsProof.Test262.IteratorShape.probe_iff
#print axioms JsProof.Test262.IteratorShape.step_iff
#print axioms JsProof.Test262.IteratorShape.steps_iff
#print axioms JsProof.Test262.IteratorShape.run_iff
#print axioms JsProof.Test262.IteratorShape.check_iff
#print axioms JsProof.Test262.IteratorShape.Passed.unique
#print axioms JsProof.Test262.IteratorShape.passBoth
#print axioms JsProof.Test262.IteratorShape.lexAll
#print axioms JsProof.Test262.IteratorShape.parse
#print axioms JsProof.Test262.IteratorShape.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem abstractTarget : accepted "assert.throws(TypeError,()=>{new Iterator();});assert.throws(TypeError,()=>{Iterator();});" = true :=
  by kernel_rfl

theorem inheritedMethod : accepted "function* g(){}let iter=g();assert.throws(TypeError,()=>{new iter.reduce(()=>1,3);});assert.throws(TypeError,()=>{new class extends Iterator{}.reduce(()=>1,3);});" = true :=
  by kernel_rfl

theorem staticMethod : accepted "function* g(){}assert.throws(TypeError,()=>{new class extends Iterator{}.from(g());});assert.throws(TypeError,()=>{new Iterator.from(g());});" = true :=
  by kernel_rfl

theorem rightOwner : accepted "assert.sameValue(Object.getPrototypeOf(Iterator.prototype.find),Function.prototype,'f');" = true :=
  by kernel_rfl

theorem wrongOwner : accepted "assert.sameValue(Object.getPrototypeOf(Iterator.find),Function.prototype,'f');" = false :=
  by kernel_rfl

theorem joins : accepted "class SubIterator extends Iterator{}assert.sameValue(new SubIterator() instanceof Iterator,true,'chain');assert.sameValue(new SubIterator() instanceof SubIterator,true,'chain');" = true :=
  by kernel_rfl

theorem miss : accepted "class SubIterator extends Iterator{}assert.sameValue(new SubIterator() instanceof Iterator,false,'chain');" = false :=
  by kernel_rfl

theorem useMissing : accepted "assert.throws(TypeError,()=>{new iter.map(()=>1);});" = false :=
  by kernel_rfl

theorem missingArgument : accepted "assert.throws(TypeError,()=>{new class extends Iterator{}.take(g());});" = false :=
  by kernel_rfl

theorem notAnInstance : accepted "assert((function*(){})().take(-1) instanceof Iterator,'lazy');" = false :=
  by kernel_rfl

theorem helperYes : accepted "assert((function*(){})().flatMap(()=>[]) instanceof Iterator,'lazy');assert((function*(){})().drop(2) instanceof Iterator,'lazy');" = true :=
  by kernel_rfl

theorem primitiveReturn : accepted "assert((function*(){})().some(()=>true) instanceof Iterator,'lazy');" = false :=
  by kernel_rfl

theorem wrongCall : accepted "function* g(){}let iter=g();assert.throws(TypeError,()=>{iter.filter(()=>true);});" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorShape
