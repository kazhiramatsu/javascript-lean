import Test262TemporalSurfaceRead
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalSurface.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem namespaceObject : checked r#"assert.sameValue(typeof Temporal,'object');verifyProperty(this,'Temporal',{writable:true,enumerable:false,configurable:true,});"# = some true := by kernel_rfl

theorem now : checked r#"assert.sameValue(typeof Temporal.Now,'object');verifyProperty(Temporal,'Now',{writable:true,enumerable:false,configurable:true,});"# = some true := by kernel_rfl

theorem prototypeObject : checked r#"assert.sameValue(typeof Temporal.Instant.prototype,'object');assert.notSameValue(Temporal.Instant.prototype,null);verifyProperty(Temporal.Instant,'prototype',{writable:false,enumerable:false,configurable:false,});"# = some true := by kernel_rfl

theorem constructorValue : checked r#"verifyProperty(Temporal.Instant.prototype,'constructor',{value:Temporal.Instant,writable:true,enumerable:false,configurable:true,});"# = some true := by kernel_rfl

theorem prototypeTag : checked r#"verifyProperty(Temporal.Instant.prototype,Symbol.toStringTag,{value:'Temporal.Instant',writable:false,enumerable:false,configurable:true,});"# = some true := by kernel_rfl

theorem otherTag : checked r#"verifyProperty(Temporal.Instant.prototype,Symbol.toStringTag,{value:'Temporal.Duration',writable:false,enumerable:false,configurable:true,});"# = some false := by kernel_rfl

theorem wrongAlias : checked r#"verifyProperty(Temporal.Instant.prototype,'constructor',{value:Temporal.PlainTime,writable:true,enumerable:false,configurable:true,});"# = none := by kernel_rfl

theorem otherType : checked r#"assert.sameValue(typeof Temporal.Instant.prototype,'function');assert.notSameValue(Temporal.Instant.prototype,null);verifyProperty(Temporal.Instant,'prototype',{writable:false,enumerable:false,configurable:false,});"# = none := by kernel_rfl

theorem callerMismatch : checked r#"assert.sameValue(typeof Temporal.Instant.prototype,'object');assert.notSameValue(Temporal.Instant.prototype,null);verifyProperty(Temporal.PlainDate,'prototype',{writable:false,enumerable:false,configurable:false,});"# = none := by kernel_rfl

theorem missingNonNull : checked r#"assert.sameValue(typeof Temporal.Instant.prototype,'object');verifyProperty(Temporal.Instant,'prototype',{writable:false,enumerable:false,configurable:false,});"# = none := by kernel_rfl

theorem misspelled : checked r#"assert.sameValue(typeof Temporal.Instants.prototype,'object');assert.notSameValue(Temporal.Instants.prototype,null);verifyProperty(Temporal.Instants,'prototype',{writable:false,enumerable:false,configurable:false,});"# = some false := by kernel_rfl

theorem noReconfiguration : checked r#"assert.sameValue(typeof Temporal.Instant.prototype,'object');assert.notSameValue(Temporal.Instant.prototype,null);verifyProperty(Temporal.Instant,'prototype',{writable:false,enumerable:false,configurable:true,});"# = some false := by kernel_rfl

theorem duplicateKey : checked r#"verifyProperty(Temporal.Instant.prototype,Symbol.toStringTag,{value:'Temporal.Instant',writable:true,writable:false,enumerable:false,configurable:true,});"# = none := by kernel_rfl

theorem trailingStatement : checked r#"verifyProperty(Temporal.Instant.prototype,'constructor',{value:Temporal.Instant,writable:true,enumerable:false,configurable:true,});Temporal.Now = null;"# = none := by kernel_rfl

end JsProof.Test262.TemporalSurface.Controls

#print axioms JsProof.Test262.TemporalSurface.registered
#print axioms JsProof.Test262.TemporalSurface.different
#print axioms JsProof.Test262.TemporalSurface.executes
#print axioms JsProof.Test262.TemporalSurface.matches_check
#print axioms JsProof.Test262.TemporalSurface.assertions
#print axioms JsProof.Test262.TemporalSurface.verified
#print axioms JsProof.Test262.TemporalSurface.realized
#print axioms JsProof.Test262.TemporalSurface.pass
#print axioms JsProof.Test262.TemporalSurface.Controls.namespaceObject
#print axioms JsProof.Test262.TemporalSurface.Controls.now
#print axioms JsProof.Test262.TemporalSurface.Controls.prototypeObject
#print axioms JsProof.Test262.TemporalSurface.Controls.constructorValue
#print axioms JsProof.Test262.TemporalSurface.Controls.prototypeTag
#print axioms JsProof.Test262.TemporalSurface.Controls.otherTag
#print axioms JsProof.Test262.TemporalSurface.Controls.wrongAlias
#print axioms JsProof.Test262.TemporalSurface.Controls.otherType
#print axioms JsProof.Test262.TemporalSurface.Controls.callerMismatch
#print axioms JsProof.Test262.TemporalSurface.Controls.missingNonNull
#print axioms JsProof.Test262.TemporalSurface.Controls.misspelled
#print axioms JsProof.Test262.TemporalSurface.Controls.noReconfiguration
#print axioms JsProof.Test262.TemporalSurface.Controls.duplicateKey
#print axioms JsProof.Test262.TemporalSurface.Controls.trailingStatement
