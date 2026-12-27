import Test262TemporalBrand
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalBrand.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := TemporalLex.lexAll body | none
  return check (← parse ts)

theorem getDay : checked r#"const day=Object.getOwnPropertyDescriptor(Temporal.PlainDate.prototype,"day").get;assert.sameValue(typeof day,"function");assert.throws(TypeError,()=>day.call(Temporal.PlainDate));assert.throws(TypeError,()=>day.call({}));assert.throws(TypeError,()=>day.call(Symbol()));assert.throws(TypeError,()=>day.call(true));"# = some true := by kernel_rfl

theorem method : checked r#"const add=Temporal.Instant.prototype.add;assert.sameValue(typeof add,"function");const args=[new Temporal.Duration(0,0,0,0,1)];assert.throws(TypeError,()=>add.apply("",args));assert.throws(TypeError,()=>add.apply(null,args));assert.throws(TypeError,()=>add.apply(undefined,args));assert.throws(TypeError,()=>add.apply(1,args));assert.throws(TypeError,()=>add.apply(Temporal.Instant.prototype,args));"# = some true := by kernel_rfl

theorem bag : checked r#"const with_=Temporal.PlainMonthDay.prototype.with;assert.sameValue(typeof with_,"function");const args=[{month:2,day:29}];assert.throws(TypeError,()=>with_.apply({},args));"# = some true := by kernel_rfl

theorem otherFamily : checked r#"const since=Temporal.PlainDate.prototype.since;assert.sameValue(typeof since,"function");const args=[new Temporal.PlainDate(2000,2,29)];assert.throws(TypeError,()=>since.apply(new Temporal.PlainTime(22),args));"# = some true := by kernel_rfl

theorem epoch : checked r#"const until=Temporal.Instant.prototype.until;assert.sameValue(typeof until,"function");const args=[new Temporal.Instant(-976n)];assert.throws(TypeError,()=>until.apply(true,args));"# = some true := by kernel_rfl

theorem utc : checked r#"const equals=Temporal.ZonedDateTime.prototype.equals;assert.sameValue(typeof equals,"function");const args=[new Temporal.ZonedDateTime(46n,"UTC")];assert.throws(TypeError,()=>equals.apply(1,args));"# = some true := by kernel_rfl

theorem hour : checked r#"const round=Temporal.PlainTime.prototype.round;assert.sameValue(typeof round,"function");const args=["hour"];assert.throws(TypeError,()=>round.apply(Symbol(),args));"# = some true := by kernel_rfl

theorem always : checked r#"const valueOf=Temporal.Duration.prototype.valueOf;assert.sameValue(typeof valueOf,"function");assert.throws(TypeError,()=>valueOf.call(new Temporal.Duration(12)));"# = some true := by kernel_rfl

theorem wrongLeap : checked r#"const equals=Temporal.PlainDate.prototype.equals;assert.sameValue(typeof equals,"function");const args=[new Temporal.PlainDate(1900,2,29)];assert.throws(TypeError,()=>equals.apply(true,args));"# = some false := by kernel_rfl

theorem badDuration : checked r#"const add=Temporal.Instant.prototype.add;assert.sameValue(typeof add,"function");const args=[new Temporal.Duration(-1,1)];assert.throws(TypeError,()=>add.apply("",args));assert.throws(TypeError,()=>add.apply(null,args));assert.throws(TypeError,()=>add.apply(undefined,args));assert.throws(TypeError,()=>add.apply(1,args));assert.throws(TypeError,()=>add.apply(Temporal.Instant.prototype,args));"# = some false := by kernel_rfl

theorem badId : checked r#"const hour=Object.getOwnPropertyDescriptor(Temporal.PlainDate.prototype,"hour").get;assert.sameValue(typeof hour,"function");assert.throws(TypeError,()=>hour.call(Temporal.PlainDate));assert.throws(TypeError,()=>hour.call({}));assert.throws(TypeError,()=>hour.call(Symbol()));assert.throws(TypeError,()=>hour.call(true));"# = some false := by kernel_rfl

theorem getterAsMethod : checked r#"const hour=Temporal.PlainTime.prototype.hour;assert.sameValue(typeof hour,"function");assert.throws(TypeError,()=>hour.call(undefined));"# = some false := by kernel_rfl

theorem methodAsGetter : checked r#"const round=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,"round").get;assert.sameValue(typeof round,"function");assert.throws(TypeError,()=>round.call(undefined));"# = some false := by kernel_rfl

theorem branded : checked r#"const day=Object.getOwnPropertyDescriptor(Temporal.PlainDate.prototype,"day").get;assert.sameValue(typeof day,"function");assert.throws(TypeError,()=>day.call(new Temporal.PlainDate(2024,1,1)));"# = some false := by kernel_rfl

theorem noThrows : checked r#"const toString=Temporal.Duration.prototype.toString;assert.sameValue(typeof toString,"function");"# = some false := by kernel_rfl

theorem arrowBreak : checked r#"const day=Object.getOwnPropertyDescriptor(Temporal.PlainDate.prototype,"day").get;assert.sameValue(typeof day,"function");assert.throws(TypeError,()/*
*/=>day.call(Temporal.PlainDate));assert.throws(TypeError,()=>day.call({}));assert.throws(TypeError,()=>day.call(Symbol()));assert.throws(TypeError,()=>day.call(true));"# = none := by kernel_rfl

theorem wrongCall : checked r#"const add=Temporal.Instant.prototype.add;assert.sameValue(typeof add,"function");const args=[new Temporal.Duration(0,0,0,0,1)];assert.throws(TypeError,()=>add.call("",args));assert.throws(TypeError,()=>add.apply(null,args));assert.throws(TypeError,()=>add.apply(undefined,args));assert.throws(TypeError,()=>add.apply(1,args));assert.throws(TypeError,()=>add.apply(Temporal.Instant.prototype,args));"# = none := by kernel_rfl

theorem wrongReceiver : checked r#"const add=Temporal.Instant.prototype.add;assert.sameValue(typeof add,"function");const args=[new Temporal.Duration(0,0,0,0,1)];assert.throws(TypeError,()=>add.apply("",args));assert.throws(TypeError,()=>add.apply(null,args));assert.throws(TypeError,()=>add.apply(undefined,args));assert.throws(TypeError,()=>add.apply(1,args));assert.throws(TypeError,()=>add.apply(Temporal.PlainDate.prototype,args));"# = none := by kernel_rfl

theorem wrongThrown : checked r#"const day=Object.getOwnPropertyDescriptor(Temporal.PlainDate.prototype,"day").get;assert.sameValue(typeof day,"function");assert.throws(RangeError,()=>day.call(Temporal.PlainDate));assert.throws(TypeError,()=>day.call({}));assert.throws(TypeError,()=>day.call(Symbol()));assert.throws(TypeError,()=>day.call(true));"# = none := by kernel_rfl

theorem hiddenEffect : checked r#"const day=Object.getOwnPropertyDescriptor(Temporal.PlainDate.prototype,"day").get;assert.sameValue(typeof day,"function");assert.throws(TypeError,()=>day.call(Temporal.PlainDate));assert.throws(TypeError,()=>day.call({}));assert.throws(TypeError,()=>day.call(Symbol()));assert.throws(TypeError,()=>day.call(true));day();"# = none := by kernel_rfl

theorem protoBag : checked r#"const with_=Temporal.PlainDate.prototype.with;assert.sameValue(typeof with_,"function");const args=[{__proto__:23}];assert.throws(TypeError,()=>with_.apply("x",args));"# = some false := by kernel_rfl

end JsProof.Test262.TemporalBrand.Controls

#print axioms JsProof.Test262.TemporalConstruct.valid
#print axioms JsProof.Test262.TemporalBrand.listed
#print axioms JsProof.Test262.TemporalBrand.captured
#print axioms JsProof.Test262.TemporalBrand.resolved
#print axioms JsProof.Test262.TemporalBrand.prepared
#print axioms JsProof.Test262.TemporalBrand.receiver
#print axioms JsProof.Test262.TemporalBrand.attempts
#print axioms JsProof.Test262.TemporalBrand.verified
#print axioms JsProof.Test262.TemporalBrand.Example.live
#print axioms JsProof.Test262.TemporalBrand.realized
#print axioms JsProof.Test262.TemporalBrand.pass
#print axioms JsProof.Test262.TemporalBrand.Controls.getDay
#print axioms JsProof.Test262.TemporalBrand.Controls.method
#print axioms JsProof.Test262.TemporalBrand.Controls.bag
#print axioms JsProof.Test262.TemporalBrand.Controls.otherFamily
#print axioms JsProof.Test262.TemporalBrand.Controls.epoch
#print axioms JsProof.Test262.TemporalBrand.Controls.utc
#print axioms JsProof.Test262.TemporalBrand.Controls.hour
#print axioms JsProof.Test262.TemporalBrand.Controls.always
#print axioms JsProof.Test262.TemporalBrand.Controls.wrongLeap
#print axioms JsProof.Test262.TemporalBrand.Controls.badDuration
#print axioms JsProof.Test262.TemporalBrand.Controls.badId
#print axioms JsProof.Test262.TemporalBrand.Controls.getterAsMethod
#print axioms JsProof.Test262.TemporalBrand.Controls.methodAsGetter
#print axioms JsProof.Test262.TemporalBrand.Controls.branded
#print axioms JsProof.Test262.TemporalBrand.Controls.noThrows
#print axioms JsProof.Test262.TemporalBrand.Controls.arrowBreak
#print axioms JsProof.Test262.TemporalBrand.Controls.wrongCall
#print axioms JsProof.Test262.TemporalBrand.Controls.wrongReceiver
#print axioms JsProof.Test262.TemporalBrand.Controls.wrongThrown
#print axioms JsProof.Test262.TemporalBrand.Controls.hiddenEffect
#print axioms JsProof.Test262.TemporalBrand.Controls.protoBag
