import Test262IteratorDetach
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Indexed.view_error
#print axioms JsProof.Objects.Iteration.Indexed.view_normal
#print axioms JsProof.Objects.Iteration.Indexed.view_closed
#print axioms JsProof.Objects.Iteration.Indexed.view_measured
#print axioms JsProof.Objects.Iteration.Indexed.view_valid
#print axioms JsProof.Objects.Iteration.Indexed.view_first_key
#print axioms JsProof.Objects.Iteration.Indexed.view_after_detach
#print axioms JsProof.Test262.IteratorDetach.lookup
#print axioms JsProof.Test262.IteratorDetach.size
#print axioms JsProof.Test262.IteratorDetach.run_loop
#print axioms JsProof.Test262.IteratorDetach.run_iff
#print axioms JsProof.Test262.IteratorDetach.check_iff
#print axioms JsProof.Test262.IteratorDetach.Passed.unique
#print axioms JsProof.Test262.IteratorDetach.passBoth
#print axioms JsProof.Test262.IteratorDetach.lexAll
#print axioms JsProof.Test262.IteratorDetach.parse
#print axioms JsProof.Test262.IteratorDetach.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem oneElement : accepted "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{var typedArray=new TA(makeCtorArg(1));var i=7;assert.throws(TypeError,()=>{for(let key of typedArray.keys()){$DETACHBUFFER(typedArray.buffer);i++;}});assert.sameValue(i,8);},null,null,['immutable']);" = true :=
  by kernel_rfl

theorem longer : accepted "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{var typedArray=new TA(makeCtorArg(257));var i=7;assert.throws(TypeError,()=>{for(let key of typedArray.keys()){$DETACHBUFFER(typedArray.buffer);i++;}});assert.sameValue(i,8);},null,null,['immutable']);" = true :=
  by kernel_rfl

theorem empty : accepted "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{var typedArray=new TA(makeCtorArg(0));var i=7;assert.throws(TypeError,()=>{for(let key of typedArray.keys()){$DETACHBUFFER(typedArray.buffer);i++;}});assert.sameValue(i,8);},null,null,['immutable']);" = false :=
  by kernel_rfl

theorem counter : accepted "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{var typedArray=new TA(makeCtorArg(1));var i=7;assert.throws(TypeError,()=>{for(let key of typedArray.keys()){$DETACHBUFFER(typedArray.buffer);i++;}});assert.sameValue(i,7);},null,null,['immutable']);" = false :=
  by kernel_rfl

theorem postfixLine : accepted "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{var typedArray=new TA(makeCtorArg(1));var i=7;assert.throws(TypeError,()=>{for(let key of typedArray.keys()){$DETACHBUFFER(typedArray.buffer);i/*\n*/++;}});assert.sameValue(i,8);},null,null,['immutable']);" = false :=
  by kernel_rfl

theorem arrow : accepted "testWithAllTypedArrayConstructors((TA,makeCtorArg)\n=>{var typedArray=new TA(makeCtorArg(1));var i=7;assert.throws(TypeError,()=>{for(let key of typedArray.keys()){$DETACHBUFFER(typedArray.buffer);i++;}});assert.sameValue(i,8);},null,null,['immutable']);" = false :=
  by kernel_rfl

theorem filter : accepted "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{var typedArray=new TA(makeCtorArg(1));var i=7;assert.throws(TypeError,()=>{for(let key of typedArray.keys()){$DETACHBUFFER(typedArray.buffer);i++;}});assert.sameValue(i,8);},null,null,['resizable']);" = false :=
  by kernel_rfl

theorem wrongView : accepted "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{var typedArray=new TA(makeCtorArg(1));var i=7;assert.throws(TypeError,()=>{for(let key of typedArray.keys()){$DETACHBUFFER(typedArray.byteLength);i++;}});assert.sameValue(i,8);},null,null,['immutable']);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorDetach
