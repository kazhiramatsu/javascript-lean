import Test262ComputedCoerce
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ComputedCoerce.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

theorem reverseNumeric :
    test "var counter=0;var key1={valueOf:function(){assert.sameValue(counter++,1,'second');return 4;},toString:null};var key2={valueOf:function(){assert.sameValue(counter++,0,'first');return 9;},toString:null};var object={[key2]:'a',[key1]:'z',};assert.sameValue(counter,2,'done');assert.sameValue(object[9],'a','data');assert.compareArray(Object.getOwnPropertyNames(object),['4','9']);" = true := by kernel_rfl

theorem reverseString :
    test "var counter=0;var key1ToString=[];var key2ToString=[];var key1={toString:function(){key1ToString.push(counter);counter+=1;return 'r';}};var key2={toString:function(){key2ToString.push(counter);counter+=1;return 'y';}};class C{[key2](){return 'z';}[key1](){return 'a';}}assert.compareArray(key1ToString,[1],'second');assert.compareArray(key2ToString,[0],'first');assert.sameValue(counter,2,'two');assert.sameValue(new C().y(),'z','correct');assert(compareArray(Object.getOwnPropertyNames(C.prototype),['constructor','y','r']),'order');" = true := by kernel_rfl

theorem postfixMismatch :
    test "var counter=0;var key1={valueOf:function(){assert.sameValue(counter++,1,'second');return 4;},toString:null};var key2={valueOf:function(){assert.sameValue(counter++,1,'first');return 9;},toString:null};var object={[key2]:'a',[key1]:'z',};assert.sameValue(counter,2,'done');assert.sameValue(object[9],'a','data');assert.compareArray(Object.getOwnPropertyNames(object),['4','9']);" = false := by kernel_rfl

theorem wrongConversion :
    test "var counter=0;var key1={valueOf:function(){assert.sameValue(counter++,1,'second');return 4;},toString:3};var key2={valueOf:function(){assert.sameValue(counter++,0,'first');return 9;},toString:null};var object={[key2]:'a',[key1]:'z',};assert.sameValue(counter,2,'done');assert.sameValue(object[9],'a','data');assert.compareArray(Object.getOwnPropertyNames(object),['4','9']);" = false := by kernel_rfl

theorem wrongFinal :
    test "var counter=0;var key1={valueOf:function(){assert.sameValue(counter++,1,'second');return 4;},toString:null};var key2={valueOf:function(){assert.sameValue(counter++,0,'first');return 9;},toString:null};var object={[key2]:'a',[key1]:'z',};assert.sameValue(counter,3,'done');assert.sameValue(object[9],'a','data');assert.compareArray(Object.getOwnPropertyNames(object),['4','9']);" = false := by kernel_rfl

theorem mutatedPush :
    test "var counter=0;var key1ToString=[];var key2ToString=[];var key1={toString:function(){key2ToString.push(counter);counter+=1;return 'r';}};var key2={toString:function(){key2ToString.push(counter);counter+=1;return 'y';}};class C{[key2](){return 'z';}[key1](){return 'a';}}assert.compareArray(key1ToString,[1],'second');assert.compareArray(key2ToString,[0],'first');assert.sameValue(counter,2,'two');assert.sameValue(new C().y(),'z','correct');assert(compareArray(Object.getOwnPropertyNames(C.prototype),['constructor','y','r']),'order');" = false := by kernel_rfl

theorem wrongOrder :
    test "var counter=0;var key1ToString=[];var key2ToString=[];var key1={toString:function(){key1ToString.push(counter);counter+=1;return 'r';}};var key2={toString:function(){key2ToString.push(counter);counter+=1;return 'y';}};class C{[key2](){return 'z';}[key1](){return 'a';}}assert.compareArray(key1ToString,[1],'second');assert.compareArray(key2ToString,[0],'first');assert.sameValue(counter,2,'two');assert.sameValue(new C().y(),'z','correct');assert(compareArray(Object.getOwnPropertyNames(C.prototype),['constructor','r','y']),'order');" = false := by kernel_rfl

theorem missingHook :
    test "var counter=0;var key1ToString=[];var key2ToString=[];var key1={toString:function(){key1ToString.push(counter);counter+=1;return 'r';}};var key2={toString:function(){counter+=1;return 'y';}};class C{[key2](){return 'z';}[key1](){return 'a';}}assert.compareArray(key1ToString,[1],'second');assert.compareArray(key2ToString,[0],'first');assert.sameValue(counter,2,'two');assert.sameValue(new C().y(),'z','correct');assert(compareArray(Object.getOwnPropertyNames(C.prototype),['constructor','y','r']),'order');" = false := by kernel_rfl

theorem extraTail :
    test "var counter=0;var key1ToString=[];var key2ToString=[];var key1={toString:function(){key1ToString.push(counter);counter+=1;return 'r';}};var key2={toString:function(){key2ToString.push(counter);counter+=1;return 'y';}};class C{[key2](){return 'z';}[key1](){return 'a';}}assert.compareArray(key1ToString,[1],'second');assert.compareArray(key2ToString,[0],'first');assert.sameValue(counter,2,'two');assert.sameValue(new C().y(),'z','correct');assert(compareArray(Object.getOwnPropertyNames(C.prototype),['constructor','y','r']),'order');counter=0;" = false := by kernel_rfl


end JsProof.Test262.ComputedCoerce.Tests

#print axioms JsProof.Test262.ComputedCoerce.lex
#print axioms JsProof.Test262.ComputedCoerce.Recording
#print axioms JsProof.Test262.ComputedCoerce.Hook
#print axioms JsProof.Test262.ComputedCoerce.Name
#print axioms JsProof.Test262.ComputedCoerce.Entry
#print axioms JsProof.Test262.ComputedCoerce.Program
#print axioms JsProof.Test262.ComputedCoerce.Program.site
#print axioms JsProof.Test262.ComputedCoerce.Read.logName
#print axioms JsProof.Test262.ComputedCoerce.Read.logs
#print axioms JsProof.Test262.ComputedCoerce.Read.recording
#print axioms JsProof.Test262.ComputedCoerce.Read.hook
#print axioms JsProof.Test262.ComputedCoerce.Read.name
#print axioms JsProof.Test262.ComputedCoerce.Read.body
#print axioms JsProof.Test262.ComputedCoerce.Read.entries
#print axioms JsProof.Test262.ComputedCoerce.Read.logExpected
#print axioms JsProof.Test262.ComputedCoerce.Read.expected
#print axioms JsProof.Test262.ComputedCoerce.Read.translate
#print axioms JsProof.Test262.ComputedCoerce.Read.tail
#print axioms JsProof.Test262.ComputedCoerce.Read.probes
#print axioms JsProof.Test262.ComputedCoerce.parse
#print axioms JsProof.Test262.ComputedCoerce.V
#print axioms JsProof.Test262.ComputedCoerce.Event
#print axioms JsProof.Test262.ComputedCoerce.State
#print axioms JsProof.Test262.ComputedCoerce.Store
#print axioms JsProof.Test262.ComputedCoerce.Keys
#print axioms JsProof.Test262.ComputedCoerce.Keys.id
#print axioms JsProof.Test262.ComputedCoerce.initial
#print axioms JsProof.Test262.ComputedCoerce.make
#print axioms JsProof.Test262.ComputedCoerce.prepare
#print axioms JsProof.Test262.ComputedCoerce.distinct
#print axioms JsProof.Test262.ComputedCoerce.update
#print axioms JsProof.Test262.ComputedCoerce.Recording.accepted
#print axioms JsProof.Test262.ComputedCoerce.runBody
#print axioms JsProof.Test262.ComputedCoerce.callable
#print axioms JsProof.Test262.ComputedCoerce.call
#print axioms JsProof.Test262.ComputedCoerce.get
#print axioms JsProof.Test262.ComputedCoerce.ops
#print axioms JsProof.Test262.ComputedCoerce.ordinary_get
#print axioms JsProof.Test262.ComputedCoerce.increment
#print axioms JsProof.Test262.ComputedCoerce.raised
#print axioms JsProof.Test262.ComputedCoerce.plain
#print axioms JsProof.Test262.ComputedCoerce.absent
#print axioms JsProof.Test262.ComputedCoerce.converted
#print axioms JsProof.Test262.ComputedCoerce.converted_iff
#print axioms JsProof.Test262.ComputedCoerce.exotic
#print axioms JsProof.Test262.ComputedCoerce.conversion_order
#print axioms JsProof.Test262.ComputedCoerce.null_fallback
#print axioms JsProof.Test262.ComputedCoerce.record
#print axioms JsProof.Test262.ComputedCoerce.evaluate
#print axioms JsProof.Test262.ComputedCoerce.converted_once
#print axioms JsProof.Test262.ComputedCoerce.StatePair
#print axioms JsProof.Test262.ComputedCoerce.step
#print axioms JsProof.Test262.ComputedCoerce.Step
#print axioms JsProof.Test262.ComputedCoerce.step_iff
#print axioms JsProof.Test262.ComputedCoerce.count
#print axioms JsProof.Test262.ComputedCoerce.exactly_once
#print axioms JsProof.Test262.ComputedCoerce.logsMatch
#print axioms JsProof.Test262.ComputedCoerce.checkLogs
#print axioms JsProof.Test262.ComputedCoerce.checkLogs_iff
#print axioms JsProof.Test262.ComputedCoerce.validate
#print axioms JsProof.Test262.ComputedCoerce.check
#print axioms JsProof.Test262.ComputedCoerce.Effects
#print axioms JsProof.Test262.ComputedCoerce.check_iff
#print axioms JsProof.Test262.ComputedCoerce.Effects.counter
#print axioms JsProof.Test262.ComputedCoerce.Pass
#print axioms JsProof.Test262.ComputedCoerce.pass_both
#print axioms JsProof.Test262.ComputedCoerce.replay
#print axioms JsProof.Test262.ComputedCoerce.Tests.reverseNumeric
#print axioms JsProof.Test262.ComputedCoerce.Tests.reverseString
#print axioms JsProof.Test262.ComputedCoerce.Tests.postfixMismatch
#print axioms JsProof.Test262.ComputedCoerce.Tests.wrongConversion
#print axioms JsProof.Test262.ComputedCoerce.Tests.wrongFinal
#print axioms JsProof.Test262.ComputedCoerce.Tests.mutatedPush
#print axioms JsProof.Test262.ComputedCoerce.Tests.wrongOrder
#print axioms JsProof.Test262.ComputedCoerce.Tests.missingHook
#print axioms JsProof.Test262.ComputedCoerce.Tests.extraTail
