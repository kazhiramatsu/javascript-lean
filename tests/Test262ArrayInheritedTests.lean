import Test262ArrayInherited
import Test262Reflexivity

/-!
Synthetic own and inherited properties, prototype replacement,
identity, false expectations and sparse visitation checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayInherited
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayInherited.lexAll
#print axioms JsProof.Test262.ArrayInherited.parse
#print axioms JsProof.Test262.ArrayInherited.verify
#print axioms JsProof.Test262.ArrayInherited.constructed
#print axioms JsProof.Test262.ArrayInherited.after_child
#print axioms JsProof.Test262.ArrayInherited.no_override
#print axioms JsProof.Test262.ArrayInherited.inherited
#print axioms JsProof.Test262.ArrayInherited.listed
#print axioms JsProof.Test262.ArrayInherited.written
#print axioms JsProof.Test262.ArrayInherited.own_slot
#print axioms JsProof.Test262.ArrayInherited.inherited_slot
#print axioms JsProof.Test262.ArrayInherited.own_beats_parent
#print axioms JsProof.Test262.ArrayInherited.inherited_read
#print axioms JsProof.Test262.ArrayInherited.ordinary_ops
#print axioms JsProof.Test262.ArrayInherited.replay
#print axioms JsProof.Test262.ArrayInherited.receiver
#print axioms JsProof.Test262.ArrayInherited.callback
#print axioms JsProof.Test262.ArrayInherited.saved
#print axioms JsProof.Test262.ArrayInherited.complete
#print axioms JsProof.Test262.ArrayInherited.unabridged
#print axioms JsProof.Test262.ArrayInherited.sound
#print axioms JsProof.Test262.ArrayInherited.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem oneMillion : sample "var kValue={};function callbackfn(val,idx,obj){if(idx===3){return val===kValue;}return false;}var obj={3:kValue,length:1000000};var newArr=Array.prototype.map.call(obj,callbackfn);assert.sameValue(newArr[3],true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.oneMillion

theorem wrongIndex : sample "var kValue={};function callbackfn(val,idx,obj){if(idx===3){return val===kValue;}return false;}var obj={3:kValue,length:1000000};var newArr=Array.prototype.map.call(obj,callbackfn);assert.sameValue(newArr[4],true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.wrongIndex

theorem inheritedObject : sample "var kValue={};function callbackfn(val,idx,obj){return (idx===3)&&(val===kValue);}var proto={3:kValue};var Con=function(){};Con.prototype=proto;var child=new Con();child.length=13;var newArr=Array.prototype.filter.call(child,callbackfn);assert.sameValue(newArr.length,1);assert.sameValue(newArr[0],kValue);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.inheritedObject

theorem badIdentity : sample "var kValue={};function callbackfn(val,idx,obj){return (idx===3)&&(val===kValue);}var proto={3:kValue};var Con=function(){};Con.prototype=proto;var child=new Con();child.length=13;var newArr=Array.prototype.filter.call(child,callbackfn);assert.sameValue(newArr.length,1);assert.sameValue(newArr[2],kValue);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.badIdentity

theorem onPrototype : sample "var kValue={};function callbackfn(val,idx,obj){return (idx===3)&&(val===kValue);}var proto={3:kValue,length:44};var Con=function(){};Con.prototype=proto;var child=new Con();var newArr=Array.prototype.filter.call(child,callbackfn);assert.sameValue(newArr.length,1);assert.sameValue(newArr[0],kValue);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.onPrototype

theorem hiddenAfterEnd : sample "var kValue={};function callbackfn(val,idx,obj){return (idx===3)&&(val===kValue);}var proto={3:kValue};var Con=function(){};Con.prototype=proto;var child=new Con();child.length=3;var newArr=Array.prototype.filter.call(child,callbackfn);assert.sameValue(newArr.length,1);assert.sameValue(newArr[0],kValue);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.hiddenAfterEnd

theorem leftKey : sample "var kValue=\"other\";function callbackfn(val,idx,obj){if(3===idx){return kValue===val;}return false;}var proto={3:kValue};var Con=function(){};Con.prototype=proto;var child=new Con();child.length=13;assert(Array.prototype.some.call(child,callbackfn));" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.leftKey

theorem heldElsewhere : sample "var kValue='x';function callbackfn(val,idx,obj){if(idx===3){return val!==kValue;}else{return true;}}var obj={3:kValue,length:35};assert.sameValue(Array.prototype.every.call(obj,callbackfn),false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.heldElsewhere

theorem arrayOwn : sample "var kValue='Y';function callbackfn(val,idx,obj){if(idx===0){return val===kValue;}return false;}Array.prototype[0]=27;var testResult=[kValue].map(callbackfn);assert.sameValue(testResult[0],true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.arrayOwn

theorem anotherIdentity : sample "var kValue='Y';function callbackfn(val,idx,obj){if(idx===1){return val===kValue;}return false;}Array.prototype[0]=27;var testResult=[kValue].map(callbackfn);assert.sameValue(testResult[0],true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.anotherIdentity

theorem savedItem : sample "var kValue={};var testResult=false;function callbackfn(val,idx,obj){if(idx===3){testResult=(val===kValue);}}var obj={3:kValue,length:1000000};Array.prototype.forEach.call(obj,callbackfn);assert(testResult);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.savedItem

theorem lineAfterReturn : sample "var kValue='x';function callbackfn(val,idx,obj){if(idx===3){return\nval!==kValue;}else{return true;}}var obj={3:kValue,length:35};assert.sameValue(Array.prototype.every.call(obj,callbackfn),false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.lineAfterReturn

theorem trailingAssertion : sample "var kValue={};function callbackfn(val,idx,obj){if(idx===3){return val===kValue;}return false;}var obj={3:kValue,length:1000000};var newArr=Array.prototype.map.call(obj,callbackfn);assert.sameValue(newArr[3],true);assert(false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayInherited.trailingAssertion

#print axioms JsProof.Objects.ArrayCallback.Gap.position_index
#print axioms JsProof.Objects.ArrayCallback.Gap.inside
#print axioms JsProof.Objects.ArrayCallback.Gap.missing
#print axioms JsProof.Objects.ArrayCallback.Gap.probe_missing
#print axioms JsProof.Objects.ArrayCallback.Gap.one
#print axioms JsProof.Objects.ArrayCallback.Gap.fill
#print axioms JsProof.Objects.ArrayCallback.Gap.restore
#print axioms JsProof.Objects.ArrayCallback.Gap.path_sound
#print axioms JsProof.Objects.ArrayCallback.Gap.run_sound
#print axioms JsProof.Objects.ArrayCallback.Gap.unabridged
#print axioms JsProof.Objects.ArrayCallback.Gap.agreement
#print axioms JsProof.Objects.ArrayCallback.Gap.schedule_independent


def hiddenParent (enumerable : Bool) : Memory :=
  let parent := plain.put (indexKey 6) (.data (num 8) true enumerable true)
  realm {prototype:=some control} parent plain plain plain {}

theorem absent_must_cover_prototypes :
    ArrayCallback.Gap.clear ⟨0,12,12,false⟩ (hiddenParent false) source 20 = false ∧
    ArrayCallback.Gap.clear ⟨0,12,12,false⟩ (hiddenParent true) source 20 = false :=
  ⟨by kernel_rfl,by kernel_rfl⟩

theorem backward_gap :
    ArrayCallback.Gap.clear ⟨0,5,12,true⟩ (hiddenParent false) source 20 = true ∧
    ArrayCallback.Gap.clear ⟨5,6,12,true⟩ (hiddenParent false) source 20 = false :=
  ⟨by kernel_rfl,by kernel_rfl⟩

theorem inherited_claim :
    let r := base .someOf (indexed 7 (.object expected)) plain
    ∃ i t, child r = some (i,t) ∧
      Get IteratorCells.invoke t i (indexKey 7) (.object i) t.nodes.length
        (.normal (.object expected),t) := by
  obtain ⟨i,t,ok,_,node,parent⟩ := inherited .someOf (indexed 7 (.object expected)) plain
  exact ⟨i,t,ok,inherited_read node rfl rfl parent (Object.own_put ..) _⟩

#print axioms JsProof.Test262.ArrayInherited.absent_must_cover_prototypes
#print axioms JsProof.Test262.ArrayInherited.backward_gap
#print axioms JsProof.Test262.ArrayInherited.inherited_claim
end JsProof.Test262.ArrayInherited
