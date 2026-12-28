import Test262Reflexivity
import Test262IntlGetter

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlGetter.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem emptyList : accepts
    "var desc = Object.getOwnPropertyDescriptor(Intl.Collator.prototype,'compare'); verifyProperty(desc.get,'length',{value:0,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl

theorem arity : accepts
    "var desc = Object.getOwnPropertyDescriptor(Intl.Collator.prototype,'compare'); verifyProperty(desc.get,'length',{value:1,writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem readSetter : accepts
    "var desc = Object.getOwnPropertyDescriptor(Intl.Collator.prototype,'compare'); verifyProperty(desc.set,'length',{value:0,writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem writeLength : accepts
    "var desc = Object.getOwnPropertyDescriptor(Intl.Collator.prototype,'compare'); verifyProperty(desc.get,'length',{value:0,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem wrongGetter : accepts
    "var desc = Object.getOwnPropertyDescriptor(Intl.NumberFormat.prototype,'compare'); verifyProperty(desc.get,'length',{value:0,writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem ifPresent : accepts
    "const propdesc = Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'caseFirst'); if (propdesc !== undefined) { const getter = propdesc.get; verifyProperty(getter,'name',{value:'get caseFirst',writable:false,enumerable:false,configurable:true}); }" = true := by kernel_rfl

theorem splitOperator : accepts
    "const propdesc = Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'caseFirst'); if (propdesc ! == undefined) { const getter = propdesc.get; verifyProperty(getter,'name',{value:'get caseFirst',writable:false,enumerable:false,configurable:true}); }" = false := by kernel_rfl

theorem shadow : accepts
    "const propdesc = Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'caseFirst'); if (propdesc !== undefined) { const getter = desc.get; verifyProperty(getter,'name',{value:'get caseFirst',writable:false,enumerable:false,configurable:true}); }" = false := by kernel_rfl

theorem skipMissing : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'caseFirst'); if(propdesc) { assert.sameValue(propdesc.set,undefined); assert.sameValue(typeof propdesc.get,'function'); verifyProperty(Intl.Locale.prototype,'caseFirst',{enumerable:false,configurable:true}); }" = true := by kernel_rfl

theorem differentKeys : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'caseFirst'); if(propdesc) { assert.sameValue(propdesc.set,undefined); assert.sameValue(typeof propdesc.get,'function'); verifyProperty(Intl.Locale.prototype,'language',{enumerable:false,configurable:true}); }" = false := by kernel_rfl

theorem opposite : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'caseFirst'); if(propdesc) { assert.sameValue(propdesc.set,null); assert.sameValue(typeof propdesc.get,'function'); verifyProperty(Intl.Locale.prototype,'caseFirst',{enumerable:false,configurable:true}); }" = false := by kernel_rfl

theorem requiredKey : accepts
    "const getter=Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'numeric').get; verifyProperty(getter,'name',{value:'get numeric',writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl

theorem wrongName : accepts
    "const getter=Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'numeric').get; verifyProperty(getter,'name',{value:'numeric',writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem unsafeOptional : accepts
    "const getter=Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'caseFirst').get; verifyProperty(getter,'name',{value:'get caseFirst',writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem otherCode : accepts
    "const getter=Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'numeric').get; verifyProperty(getter,'name',{value:'get numeric',writable:false,enumerable:false,configurable:true}); getter();" = false := by kernel_rfl

end JsProof.Test262.IntlGetter.Controls

#print axioms JsProof.Test262.IntlGetter.enters
#print axioms JsProof.Test262.IntlGetter.skipped
#print axioms JsProof.Test262.IntlGetter.different
#print axioms JsProof.Test262.IntlGetter.correct
#print axioms JsProof.Test262.IntlGetter.tested
#print axioms JsProof.Test262.IntlGetter.constant
#print axioms JsProof.Test262.IntlGetter.Frame.slot
#print axioms JsProof.Test262.IntlGetter.Frame.required
#print axioms JsProof.Test262.IntlGetter.bind
#print axioms JsProof.Test262.IntlGetter.execute
#print axioms JsProof.Test262.IntlGetter.verified
#print axioms JsProof.Test262.IntlGetter.initial
#print axioms JsProof.Test262.IntlGetter.realized
#print axioms JsProof.Test262.IntlGetter.optional
#print axioms JsProof.Test262.IntlGetter.lexAll
#print axioms JsProof.Test262.IntlGetter.parse
#print axioms JsProof.Test262.IntlGetter.pass
#print axioms JsProof.Test262.IntlGetter.Controls.emptyList
#print axioms JsProof.Test262.IntlGetter.Controls.arity
#print axioms JsProof.Test262.IntlGetter.Controls.readSetter
#print axioms JsProof.Test262.IntlGetter.Controls.writeLength
#print axioms JsProof.Test262.IntlGetter.Controls.wrongGetter
#print axioms JsProof.Test262.IntlGetter.Controls.ifPresent
#print axioms JsProof.Test262.IntlGetter.Controls.splitOperator
#print axioms JsProof.Test262.IntlGetter.Controls.shadow
#print axioms JsProof.Test262.IntlGetter.Controls.skipMissing
#print axioms JsProof.Test262.IntlGetter.Controls.differentKeys
#print axioms JsProof.Test262.IntlGetter.Controls.opposite
#print axioms JsProof.Test262.IntlGetter.Controls.requiredKey
#print axioms JsProof.Test262.IntlGetter.Controls.wrongName
#print axioms JsProof.Test262.IntlGetter.Controls.unsafeOptional
#print axioms JsProof.Test262.IntlGetter.Controls.otherCode
