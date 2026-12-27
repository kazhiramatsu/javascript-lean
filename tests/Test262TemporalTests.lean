import Test262TemporalProperty
import Test262TemporalNew
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalControls
open Values

private def property (body : String) : Option Bool := do
  let .ok ts := Source.lexAll body | none
  return TemporalMetadata.check (← TemporalMetadata.parse ts)

private def construct (body : String) : Option Bool := do
  let .ok ts := Arrow.lexAll body | none
  return TemporalNew.check (← TemporalNew.parse ts)

theorem metadata : property r#"verifyProperty(Temporal.PlainMonthDay,'length',{value:2,writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem optional : property r#"verifyProperty(Temporal.PlainMonthDay,'length',{value:3,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem ordinary : property r#"assert.sameValue(typeof Temporal.PlainTime.compare,'function');verifyProperty(Temporal.PlainTime,'compare',{writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem wrongType : property r#"assert.sameValue(typeof Temporal.PlainTime.compare,'object');verifyProperty(Temporal.PlainTime,'compare',{writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem changedTarget : property r#"assert.sameValue(typeof Temporal.Instant.compare,'function');verifyProperty(Temporal.PlainTime,'compare',{writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem unknown : property r#"verifyProperty(Temporal.PlainTime.prototype,'compare',{writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem callee : property r#"verifyProperty(Temporal.Duration.prototype.round,'name',{value:'round',writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem misnamed : property r#"verifyProperty(Temporal.Duration.prototype.round,'name',{value:'total',writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem immutable : property r#"verifyProperty(Temporal.Instant.from,'name',{value:'from',writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem extra : property r#"verifyProperty(Temporal.Now.instant,'length',{value:0,writable:false,enumerable:false,configurable:true});x();"# = none := by kernel_rfl

theorem first : construct r#"assert.sameValue(isConstructor(Temporal.Now.instant),false);assert.throws(TypeError,()=>{new Temporal.Now.instant();});"# = some true := by kernel_rfl

theorem both : construct r#"assert.throws(TypeError,()=>{new Temporal.Duration.prototype.subtract();});assert.sameValue(isConstructor(Temporal.Duration.prototype.subtract),false);"# = some true := by kernel_rfl

theorem independent : construct r#"assert.throws(TypeError,()=>{new Temporal.Now.instant();});assert.sameValue(isConstructor(Temporal.Instant.from),false);"# = some true := by kernel_rfl

theorem missingLeft : construct r#"assert.throws(TypeError,()=>{new Temporal.Instant.create();});assert.sameValue(isConstructor(Temporal.Instant.from),false);"# = some false := by kernel_rfl

theorem missingRight : construct r#"assert.throws(TypeError,()=>{new Temporal.Now.instant();});assert.sameValue(isConstructor(Temporal.Now.clock),false);"# = some false := by kernel_rfl

theorem getter : construct r#"assert.throws(TypeError,()=>{new Temporal.Instant.prototype.epochNanoseconds();});assert.sameValue(isConstructor(Temporal.Instant.from),false);"# = some false := by kernel_rfl

theorem realConstructor : construct r#"assert.throws(TypeError,()=>{new Temporal.PlainDate();});assert.sameValue(isConstructor(Temporal.Instant.from),false);"# = none := by kernel_rfl

theorem breakBeforeArrow : construct r#"assert.throws(TypeError,()
=>{new Temporal.Instant.from();});assert.sameValue(isConstructor(Temporal.Instant.from),false);"# = none := by kernel_rfl

theorem extraArg : construct r#"assert.throws(TypeError,()=>{new Temporal.Now.instant(f());});assert.sameValue(isConstructor(Temporal.Instant.from),false);"# = none := by kernel_rfl

end JsProof.Test262.TemporalControls

#print axioms JsProof.Test262.TemporalMetadata.stable
#print axioms JsProof.Test262.TemporalMetadata.independent
#print axioms JsProof.Test262.TemporalMetadata.observed
#print axioms JsProof.Test262.TemporalMetadata.verified
#print axioms JsProof.Test262.TemporalMetadata.pass
#print axioms JsProof.Test262.TemporalNew.verified
#print axioms JsProof.Test262.TemporalNew.invalidNewTarget
#print axioms JsProof.Test262.TemporalNew.pass
#print axioms JsProof.Test262.TemporalControls.metadata
#print axioms JsProof.Test262.TemporalControls.optional
#print axioms JsProof.Test262.TemporalControls.ordinary
#print axioms JsProof.Test262.TemporalControls.wrongType
#print axioms JsProof.Test262.TemporalControls.changedTarget
#print axioms JsProof.Test262.TemporalControls.unknown
#print axioms JsProof.Test262.TemporalControls.callee
#print axioms JsProof.Test262.TemporalControls.misnamed
#print axioms JsProof.Test262.TemporalControls.immutable
#print axioms JsProof.Test262.TemporalControls.extra
#print axioms JsProof.Test262.TemporalControls.first
#print axioms JsProof.Test262.TemporalControls.both
#print axioms JsProof.Test262.TemporalControls.independent
#print axioms JsProof.Test262.TemporalControls.missingLeft
#print axioms JsProof.Test262.TemporalControls.missingRight
#print axioms JsProof.Test262.TemporalControls.getter
#print axioms JsProof.Test262.TemporalControls.realConstructor
#print axioms JsProof.Test262.TemporalControls.breakBeforeArrow
#print axioms JsProof.Test262.TemporalControls.extraArg
