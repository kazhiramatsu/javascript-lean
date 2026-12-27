import Test262Sort
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SortScripts.SetterControls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check (ss.any usesComparison) ss)
    | none => none
  | .error _ => none

theorem getterGrow : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x.length=x.length+1;return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x.length,4);"# = some true := by kernel_rfl

theorem getterGrowWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x.length=x.length+1;return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x.length,3);"# = some false := by kernel_rfl

theorem getterDeleteNext : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){delete x[2];return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[0],4);"# = some true := by kernel_rfl

theorem getterDeleteNextWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){delete x[2];return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem getterDeletePrior : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){delete x[0];return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem getterDeletePriorWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){delete x[0];return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[0],4);"# = some false := by kernel_rfl

theorem setterKeepsPrevious : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x[0]=9;this.foo=v;}});x.sort();assert.sameValue(x[0],9);"# = some true := by kernel_rfl

theorem setterKeepsPreviousWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x[0]=9;this.foo=v;}});x.sort();assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem setterChangesSuccessor : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x[2]=9;this.foo=v;}});x.sort();assert.sameValue(x[2],undefined);"# = some true := by kernel_rfl

theorem setterChangesSuccessorWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x[2]=9;this.foo=v;}});x.sort();assert.sameValue(x[2],9);"# = some false := by kernel_rfl

theorem setterPush : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x.push(6);this.foo=v;}});x.sort();assert.sameValue(x[3],6);"# = some true := by kernel_rfl

theorem setterPushWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x.push(6);this.foo=v;}});x.sort();assert.sameValue(x[3],undefined);"# = some false := by kernel_rfl

theorem setterPop : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x.pop();this.foo=v;}});x.sort();assert.sameValue(x.length,3);"# = some true := by kernel_rfl

theorem setterPopWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x.pop();this.foo=v;}});x.sort();assert.sameValue(x.length,2);"# = some false := by kernel_rfl

theorem setterShrink : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x.length=x.length-1;this.foo=v;}});x.sort();assert.sameValue(x.length,3);"# = some true := by kernel_rfl

theorem setterShrinkWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x.length=x.length-1;this.foo=v;}});x.sort();assert.sameValue(x.length,2);"# = some false := by kernel_rfl

theorem setterGrow : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x.length=x.length+1;this.foo=v;}});x.sort();assert.sameValue(x.length,4);"# = some true := by kernel_rfl

theorem setterGrowWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){x.length=x.length+1;this.foo=v;}});x.sort();assert.sameValue(x.length,3);"# = some false := by kernel_rfl

theorem setterDeleteNext : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){delete x[2];this.foo=v;}});x.sort();assert.sameValue(x.hasOwnProperty(2),true);"# = some true := by kernel_rfl

theorem setterDeleteNextWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){delete x[2];this.foo=v;}});x.sort();assert.sameValue(x.hasOwnProperty(2),false);"# = some false := by kernel_rfl

theorem setterDeletePrior : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){delete x[0];this.foo=v;}});x.sort();assert.sameValue(x.hasOwnProperty(0),false);"# = some true := by kernel_rfl

theorem setterDeletePriorWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){delete x[0];this.foo=v;}});x.sort();assert.sameValue(x.hasOwnProperty(0),true);"# = some false := by kernel_rfl

theorem setterReceivesValue : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x.foo,4);"# = some true := by kernel_rfl

theorem setterReceivesValueWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x.foo,1);"# = some false := by kernel_rfl

theorem setterViaPrototype : checked r#"const x=[4,,1];Object.defineProperty(Array.prototype,'1',{get(){return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x.foo,4);"# = some true := by kernel_rfl

theorem setterViaPrototypeWrong : checked r#"const x=[4,,1];Object.defineProperty(Array.prototype,'1',{get(){return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x.foo,undefined);"# = some false := by kernel_rfl

theorem getterViaPrototype : checked r#"const x=[4,,1];x.foo=2;Object.defineProperty(Array.prototype,'1',{get(){return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[2],4);"# = some true := by kernel_rfl

theorem getterViaPrototypeWrong : checked r#"const x=[4,,1];x.foo=2;Object.defineProperty(Array.prototype,'1',{get(){return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[2],undefined);"# = some false := by kernel_rfl

theorem readBeforeWrite : checked r#"var x=[4,,1];Object.defineProperty(x,'1',{get(){x[2]=6;throw new Error();}});assert.throws(Error,function(){x.sort();});assert.sameValue(x[2],6);"# = some true := by kernel_rfl

theorem readBeforeWriteWrong : checked r#"var x=[4,,1];Object.defineProperty(x,'1',{get(){x[2]=6;throw new Error();}});assert.throws(Error,function(){x.sort();});assert.sameValue(x[2],1);"# = some false := by kernel_rfl

theorem readStops : checked r#"var x=[4,,1];Object.defineProperty(x,'1',{get(){throw new Error();}});assert.throws(Error,function(){x.toSorted();});assert.sameValue(x[0],4);"# = some true := by kernel_rfl

theorem readStopsWrong : checked r#"var x=[4,,1];Object.defineProperty(x,'1',{get(){throw new Error();}});assert.throws(Error,function(){x.toSorted();});assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem partialWrite : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return 2;},set(v){x[2]=8;throw new Error();}});assert.throws(Error,function(){x.sort();});assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem partialWriteWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return 2;},set(v){x[2]=8;throw new Error();}});assert.throws(Error,function(){x.sort();});assert.sameValue(x[0],4);"# = some false := by kernel_rfl

theorem partialSetter : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return 2;},set(v){x[2]=8;throw new Error();}});assert.throws(Error,function(){x.sort();});assert.sameValue(x[2],8);"# = some true := by kernel_rfl

theorem partialSetterWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return 2;},set(v){x[2]=8;throw new Error();}});assert.throws(Error,function(){x.sort();});assert.sameValue(x[2],4);"# = some false := by kernel_rfl

end JsProof.Test262.SortScripts.SetterControls

#print axioms JsProof.Test262.SortScripts.SetterControls.getterGrow
#print axioms JsProof.Test262.SortScripts.SetterControls.getterGrowWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.getterDeleteNext
#print axioms JsProof.Test262.SortScripts.SetterControls.getterDeleteNextWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.getterDeletePrior
#print axioms JsProof.Test262.SortScripts.SetterControls.getterDeletePriorWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.setterKeepsPrevious
#print axioms JsProof.Test262.SortScripts.SetterControls.setterKeepsPreviousWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.setterChangesSuccessor
#print axioms JsProof.Test262.SortScripts.SetterControls.setterChangesSuccessorWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.setterPush
#print axioms JsProof.Test262.SortScripts.SetterControls.setterPushWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.setterPop
#print axioms JsProof.Test262.SortScripts.SetterControls.setterPopWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.setterShrink
#print axioms JsProof.Test262.SortScripts.SetterControls.setterShrinkWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.setterGrow
#print axioms JsProof.Test262.SortScripts.SetterControls.setterGrowWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.setterDeleteNext
#print axioms JsProof.Test262.SortScripts.SetterControls.setterDeleteNextWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.setterDeletePrior
#print axioms JsProof.Test262.SortScripts.SetterControls.setterDeletePriorWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.setterReceivesValue
#print axioms JsProof.Test262.SortScripts.SetterControls.setterReceivesValueWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.setterViaPrototype
#print axioms JsProof.Test262.SortScripts.SetterControls.setterViaPrototypeWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.getterViaPrototype
#print axioms JsProof.Test262.SortScripts.SetterControls.getterViaPrototypeWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.readBeforeWrite
#print axioms JsProof.Test262.SortScripts.SetterControls.readBeforeWriteWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.readStops
#print axioms JsProof.Test262.SortScripts.SetterControls.readStopsWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.partialWrite
#print axioms JsProof.Test262.SortScripts.SetterControls.partialWriteWrong
#print axioms JsProof.Test262.SortScripts.SetterControls.partialSetter
#print axioms JsProof.Test262.SortScripts.SetterControls.partialSetterWrong
