import Test262Reflexivity
import Test262IntlBrand

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBrand.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem ownGetter : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Collator.prototype,\"compare\");const invalidValues=[undefined,null,true,\"\",Symbol(),1,{},Intl.Collator.prototype,];for(const invalidValue of invalidValues){assert.throws(TypeError,()=>propdesc.get.call(invalidValue));}" = true := by kernel_rfl

theorem condition : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Locale.prototype,\"numeric\");if(propdesc!==undefined){const invalidValues=[undefined,null,true,\"\",Symbol(),1,{},Intl.Locale.prototype,];for(const invalidValue of invalidValues){assert.throws(TypeError,()=>propdesc.get.call(invalidValue));}}" = true := by kernel_rfl

theorem argumentOrder : accepts
    "const select=Intl.PluralRules.prototype.select;assert.sameValue(typeof select,\"function\");assert.throws(TypeError,()=>select.call(undefined,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(null,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(true,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(\"\",{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(Symbol(),{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(1,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call({},{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(Intl.PluralRules,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(Intl.PluralRules.prototype,{years:2}),\"receiver\");" = true := by kernel_rfl

theorem noNumericGuard : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Locale.prototype,\"numeric\");const invalidValues=[undefined,null,true,\"\",Symbol(),1,{},Intl.Locale.prototype,];for(const invalidValue of invalidValues){assert.throws(TypeError,()=>propdesc.get.call(invalidValue));}" = false := by kernel_rfl

theorem legacy : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.NumberFormat.prototype,\"format\");const invalidValues=[undefined,null,true,\"\",Symbol(),1,{},Intl.NumberFormat.prototype,];for(const invalidValue of invalidValues){assert.throws(TypeError,()=>propdesc.get.call(invalidValue));}" = false := by kernel_rfl

theorem unknown : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Collator.prototype,\"missing\");const invalidValues=[undefined,null,true,\"\",Symbol(),1,{},Intl.Collator.prototype,];for(const invalidValue of invalidValues){assert.throws(TypeError,()=>propdesc.get.call(invalidValue));}" = false := by kernel_rfl

theorem wrongSlot : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Collator.prototype,\"compare\");const invalidValues=[undefined,null,true,\"\",Symbol(),1,{},Intl.Collator.prototype,];for(const invalidValue of invalidValues){assert.throws(TypeError,()=>propdesc.set.call(invalidValue));}" = false := by kernel_rfl

theorem notArrow : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Collator.prototype,\"compare\");const invalidValues=[undefined,null,true,\"\",Symbol(),1,{},Intl.Collator.prototype,];for(const invalidValue of invalidValues){assert.throws(TypeError,()/*\n*/=>propdesc.get.call(invalidValue));}" = false := by kernel_rfl

theorem extra : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Collator.prototype,\"compare\");const invalidValues=[undefined,null,true,\"\",Symbol(),1,{},Intl.Collator.prototype,];for(const invalidValue of invalidValues){assert.throws(TypeError,()=>propdesc.get.call(invalidValue));}0;" = false := by kernel_rfl

theorem skipped : accepts
    "const propdesc=Object.getOwnPropertyDescriptor(Intl.Collator.prototype,\"compare\");const invalidValues=[undefined,null,\"\",Symbol(),1,{},Intl.Collator.prototype,];for(const invalidValue of invalidValues){assert.throws(TypeError,()=>propdesc.get.call(invalidValue));}" = false := by kernel_rfl

theorem receiver : accepts
    "const select=Intl.PluralRules.prototype.select;assert.sameValue(typeof select,\"function\");assert.throws(TypeError,()=>select.call(undefined,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(null,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(true,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(\"\",{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(Symbol(),{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(1,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(Intl,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(Intl.PluralRules,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(Intl.PluralRules.prototype,{years:2}),\"receiver\");" = false := by kernel_rfl

theorem unsafeArg : accepts
    "const select=Intl.PluralRules.prototype.select;assert.sameValue(typeof select,\"function\");assert.throws(TypeError,()=>select.call(undefined,{years:select()}),\"receiver\");assert.throws(TypeError,()=>select.call(null,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(true,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(\"\",{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(Symbol(),{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(1,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call({},{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(Intl.PluralRules,{years:2}),\"receiver\");assert.throws(TypeError,()=>select.call(Intl.PluralRules.prototype,{years:2}),\"receiver\");" = false := by kernel_rfl

end JsProof.Test262.IntlBrand.Controls

#print axioms JsProof.Objects.Intl.reject
#print axioms JsProof.Objects.Intl.rejects_iff
#print axioms JsProof.Objects.Intl.accepts
#print axioms JsProof.Objects.Intl.separate
#print axioms JsProof.Test262.IntlBrand.listed
#print axioms JsProof.Test262.IntlBrand.captures
#print axioms JsProof.Test262.IntlBrand.live
#print axioms JsProof.Test262.IntlBrand.resolves
#print axioms JsProof.Test262.IntlBrand.skips
#print axioms JsProof.Test262.IntlBrand.absent
#print axioms JsProof.Test262.IntlBrand.compatible
#print axioms JsProof.Test262.IntlBrand.freshArguments
#print axioms JsProof.Test262.IntlBrand.distinct
#print axioms JsProof.Test262.IntlBrand.loaded
#print axioms JsProof.Test262.IntlBrand.readable
#print axioms JsProof.Test262.IntlBrand.executed
#print axioms JsProof.Test262.IntlBrand.attempts
#print axioms JsProof.Test262.IntlBrand.rejects
#print axioms JsProof.Test262.IntlBrand.setup
#print axioms JsProof.Test262.IntlBrand.iterated
#print axioms JsProof.Test262.IntlBrand.liftWalk
#print axioms JsProof.Test262.IntlBrand.Sequence.lift
#print axioms JsProof.Test262.IntlBrand.completed
#print axioms JsProof.Test262.IntlBrand.verified
#print axioms JsProof.Test262.IntlBrand.pass
#print axioms JsProof.Test262.IntlBrand.Controls.ownGetter
#print axioms JsProof.Test262.IntlBrand.Controls.condition
#print axioms JsProof.Test262.IntlBrand.Controls.argumentOrder
#print axioms JsProof.Test262.IntlBrand.Controls.noNumericGuard
#print axioms JsProof.Test262.IntlBrand.Controls.legacy
#print axioms JsProof.Test262.IntlBrand.Controls.unknown
#print axioms JsProof.Test262.IntlBrand.Controls.wrongSlot
#print axioms JsProof.Test262.IntlBrand.Controls.notArrow
#print axioms JsProof.Test262.IntlBrand.Controls.extra
#print axioms JsProof.Test262.IntlBrand.Controls.skipped
#print axioms JsProof.Test262.IntlBrand.Controls.receiver
#print axioms JsProof.Test262.IntlBrand.Controls.unsafeArg
