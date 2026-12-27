import Test262TemporalBuiltin
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalBuiltin.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem member : checked r#"assert.sameValue(Object.isExtensible(Temporal.PlainDate.prototype.toString),true);assert.sameValue(Object.prototype.toString.call(Temporal.PlainDate.prototype.toString),"[object Function]");assert.sameValue(Object.getPrototypeOf(Temporal.PlainDate.prototype.toString),Function.prototype);assert.sameValue(Temporal.PlainDate.prototype.toString.hasOwnProperty("prototype"),false);"# = some true := by kernel_rfl

theorem staticMethod : checked r#"assert.sameValue(Object.isExtensible(Temporal.Instant.fromEpochMilliseconds),true);assert.sameValue(Object.prototype.toString.call(Temporal.Instant.fromEpochMilliseconds),"[object Function]");assert.sameValue(Object.getPrototypeOf(Temporal.Instant.fromEpochMilliseconds),Function.prototype);assert.sameValue(Temporal.Instant.fromEpochMilliseconds.hasOwnProperty("prototype"),false);"# = some true := by kernel_rfl

theorem ctor : checked r#"assert.sameValue(Object.isExtensible(Temporal.ZonedDateTime),true);assert.sameValue(Object.prototype.toString.call(Temporal.ZonedDateTime),"[object Function]");assert.sameValue(Object.getPrototypeOf(Temporal.ZonedDateTime),Function.prototype);assert.sameValue(typeof Temporal.ZonedDateTime.prototype,"object");"# = some true := by kernel_rfl

theorem prototypeValue : checked r#"const {Instant}=Temporal;assert.sameValue(Object.isExtensible(Instant.prototype),true);assert.sameValue(Object.prototype.toString.call(Instant.prototype),"[object Temporal.Instant]");assert.sameValue(Object.getPrototypeOf(Instant.prototype),Object.prototype);assert.sameValue(Instant.prototype.hasOwnProperty("prototype"),false);"# = some true := by kernel_rfl

theorem namespaceClock : checked r#"assert.sameValue(Object.isExtensible(Temporal.Now),true);assert.sameValue(Object.prototype.toString.call(Temporal.Now),"[object Temporal.Now]");assert.sameValue(Object.getPrototypeOf(Temporal.Now),Object.prototype);assert.sameValue(Temporal.Now.prototype,undefined);"# = some true := by kernel_rfl

theorem misspelled : checked r#"assert.sameValue(Object.isExtensible(Temporal.PlainDate.prototype.toStirng),true);assert.sameValue(Object.prototype.toString.call(Temporal.PlainDate.prototype.toStirng),"[object Function]");assert.sameValue(Object.getPrototypeOf(Temporal.PlainDate.prototype.toStirng),Function.prototype);assert.sameValue(Temporal.PlainDate.prototype.toStirng.hasOwnProperty("prototype"),false);"# = some false := by kernel_rfl

theorem unknownOwner : checked r#"assert.sameValue(Object.isExtensible(Temporal.PlainDay.prototype.toString),true);assert.sameValue(Object.prototype.toString.call(Temporal.PlainDay.prototype.toString),"[object Function]");assert.sameValue(Object.getPrototypeOf(Temporal.PlainDay.prototype.toString),Function.prototype);assert.sameValue(Temporal.PlainDay.prototype.toString.hasOwnProperty("prototype"),false);"# = some false := by kernel_rfl

theorem accessor : checked r#"assert.sameValue(Object.isExtensible(Temporal.PlainDate.prototype.day),true);assert.sameValue(Object.prototype.toString.call(Temporal.PlainDate.prototype.day),"[object Function]");assert.sameValue(Object.getPrototypeOf(Temporal.PlainDate.prototype.day),Function.prototype);assert.sameValue(Temporal.PlainDate.prototype.day.hasOwnProperty("prototype"),false);"# = some false := by kernel_rfl

theorem wrongParent : checked r#"assert.sameValue(Object.isExtensible(Temporal.ZonedDateTime),true);assert.sameValue(Object.prototype.toString.call(Temporal.ZonedDateTime),"[object Function]");assert.sameValue(Object.getPrototypeOf(Temporal.ZonedDateTime),Object.prototype);assert.sameValue(typeof Temporal.ZonedDateTime.prototype,"object");"# = some false := by kernel_rfl

theorem wrongType : checked r#"assert.sameValue(Object.isExtensible(Temporal.ZonedDateTime),true);assert.sameValue(Object.prototype.toString.call(Temporal.ZonedDateTime),"[object Function]");assert.sameValue(Object.getPrototypeOf(Temporal.ZonedDateTime),Function.prototype);assert.sameValue(typeof Temporal.ZonedDateTime.prototype,"function");"# = some false := by kernel_rfl

theorem wrongTag : checked r#"const {Instant}=Temporal;assert.sameValue(Object.isExtensible(Instant.prototype),true);assert.sameValue(Object.prototype.toString.call(Instant.prototype),"[object Instant]");assert.sameValue(Object.getPrototypeOf(Instant.prototype),Object.prototype);assert.sameValue(Instant.prototype.hasOwnProperty("prototype"),false);"# = some false := by kernel_rfl

theorem notExtensible : checked r#"const {Instant}=Temporal;assert.sameValue(Object.isExtensible(Instant.prototype),false);assert.sameValue(Object.prototype.toString.call(Instant.prototype),"[object Temporal.Instant]");assert.sameValue(Object.getPrototypeOf(Instant.prototype),Object.prototype);assert.sameValue(Instant.prototype.hasOwnProperty("prototype"),false);"# = some false := by kernel_rfl

theorem badPrototype : checked r#"assert.sameValue(Object.isExtensible(Temporal.PlainDate.prototype.toString),true);assert.sameValue(Object.prototype.toString.call(Temporal.PlainDate.prototype.toString),"[object Function]");assert.sameValue(Object.getPrototypeOf(Temporal.PlainDate.prototype.toString),Function.prototype);assert.sameValue(Temporal.PlainDate.prototype.toString.hasOwnProperty("prototype"),true);"# = some false := by kernel_rfl

theorem mismatchedPath : checked r#"assert.sameValue(Object.isExtensible(Temporal.PlainDate.prototype.toString),true);assert.sameValue(Object.prototype.toString.call(Temporal.PlainDate.prototype.toString),"[object Function]");assert.sameValue(Object.getPrototypeOf(Temporal.PlainTime.prototype.toString),Function.prototype);assert.sameValue(Temporal.PlainDate.prototype.toString.hasOwnProperty("prototype"),false);"# = none := by kernel_rfl

theorem mismatchedAlias : checked r#"const {Duration}=Temporal;assert.sameValue(Object.isExtensible(Instant.prototype),true);assert.sameValue(Object.prototype.toString.call(Instant.prototype),"[object Temporal.Instant]");assert.sameValue(Object.getPrototypeOf(Instant.prototype),Object.prototype);assert.sameValue(Instant.prototype.hasOwnProperty("prototype"),false);"# = none := by kernel_rfl

theorem trailing : checked r#"const {Instant}=Temporal;assert.sameValue(Object.isExtensible(Instant.prototype),true);assert.sameValue(Object.prototype.toString.call(Instant.prototype),"[object Temporal.Instant]");assert.sameValue(Object.getPrototypeOf(Instant.prototype),Object.prototype);assert.sameValue(Instant.prototype.hasOwnProperty("prototype"),false);throw 0;"# = none := by kernel_rfl

end JsProof.Test262.TemporalBuiltin.Controls

#print axioms JsProof.Test262.TemporalBuiltin.selected
#print axioms JsProof.Test262.TemporalBuiltin.listed
#print axioms JsProof.Test262.TemporalBuiltin.matches_check
#print axioms JsProof.Test262.TemporalBuiltin.bound
#print axioms JsProof.Test262.TemporalBuiltin.resolved
#print axioms JsProof.Test262.TemporalBuiltin.tag_read
#print axioms JsProof.Test262.TemporalBuiltin.rendered
#print axioms JsProof.Test262.TemporalBuiltin.display_run
#print axioms JsProof.Test262.TemporalBuiltin.last
#print axioms JsProof.Test262.TemporalBuiltin.verified
#print axioms JsProof.Test262.TemporalBuiltin.Example.live
#print axioms JsProof.Test262.TemporalBuiltin.realized
#print axioms JsProof.Test262.TemporalBuiltin.pass
#print axioms JsProof.Test262.TemporalBuiltin.Controls.member
#print axioms JsProof.Test262.TemporalBuiltin.Controls.staticMethod
#print axioms JsProof.Test262.TemporalBuiltin.Controls.ctor
#print axioms JsProof.Test262.TemporalBuiltin.Controls.prototypeValue
#print axioms JsProof.Test262.TemporalBuiltin.Controls.namespaceClock
#print axioms JsProof.Test262.TemporalBuiltin.Controls.misspelled
#print axioms JsProof.Test262.TemporalBuiltin.Controls.unknownOwner
#print axioms JsProof.Test262.TemporalBuiltin.Controls.accessor
#print axioms JsProof.Test262.TemporalBuiltin.Controls.wrongParent
#print axioms JsProof.Test262.TemporalBuiltin.Controls.wrongType
#print axioms JsProof.Test262.TemporalBuiltin.Controls.wrongTag
#print axioms JsProof.Test262.TemporalBuiltin.Controls.notExtensible
#print axioms JsProof.Test262.TemporalBuiltin.Controls.badPrototype
#print axioms JsProof.Test262.TemporalBuiltin.Controls.mismatchedPath
#print axioms JsProof.Test262.TemporalBuiltin.Controls.mismatchedAlias
#print axioms JsProof.Test262.TemporalBuiltin.Controls.trailing
