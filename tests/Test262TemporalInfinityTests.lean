import Test262TemporalInfinity
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalInfinity.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem plain : checked r#"const base={year:1998,month:12,day:31};[Infinity,-Infinity].forEach((inf)=>{["day","month"].forEach((prop)=>{["constrain","reject"].forEach((overflow)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:inf}, {overflow}),`${prop} property cannot be ${inf} (overflow ${overflow}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:obj}, {overflow}));assert.compareArray(calls,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});});"# = some true := by kernel_rfl

theorem paired : checked r#"const other=new Temporal.PlainDate(1998,12,31);const base={year:1998,month:12,day:31};[Infinity,-Infinity].forEach((inf)=>{["day","month"].forEach((prop)=>{assert.throws(RangeError,()=>Temporal.PlainDate.compare({...base,[prop]:inf},other),`${prop} property cannot be ${inf}`);assert.throws(RangeError,()=>Temporal.PlainDate.compare(other,{...base,[prop]:inf}),`${prop} property cannot be ${inf}`);const calls1=[];const obj1=TemporalHelpers.toPrimitiveObserver(calls1,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.compare({...base,[prop]:obj1},other));assert.compareArray(calls1,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");const calls2=[];const obj2=TemporalHelpers.toPrimitiveObserver(calls2,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.compare(other,{...base,[prop]:obj2}));assert.compareArray(calls2,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});"# = some true := by kernel_rfl

theorem explicitDay : checked r#"const instance=new Temporal.PlainYearMonth(2012,3);[Infinity,-Infinity].forEach((inf)=>{assert.throws(RangeError,()=>instance.toPlainDate({day:inf}),`day property cannot be ${inf}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,"day");assert.throws(RangeError,()=>instance.toPlainDate({day:obj}));assert.compareArray(calls,["get day.valueOf","call day.valueOf"],"it fails after fetching the primitive value");});"# = some true := by kernel_rfl

theorem optionalMode : checked r#"const instance=new Temporal.PlainTime(22,11);[Infinity,-Infinity].forEach((inf)=>{["hour","second"].forEach((prop)=>{["constrain","reject"].forEach((overflow)=>{assert.throws(RangeError,()=>instance.with({[prop]:inf}, {overflow}),`${prop} property cannot be ${inf} (overflow ${overflow}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,prop);assert.throws(RangeError,()=>instance.with({[prop]:obj}, {overflow}));assert.compareArray(calls,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});});"# = some true := by kernel_rfl

theorem zoned : checked r#"const instance=new Temporal.ZonedDateTime(99_001n,'UTC');const base={year:2021,month:10,day:17,timeZone:'UTC'};[Infinity,-Infinity].forEach((inf)=>{["year","hour"].forEach((prop)=>{assert.throws(RangeError,()=>instance.equals({...base,[prop]:inf}),`${prop} property cannot be ${inf}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,prop);assert.throws(RangeError,()=>instance.equals({...base,[prop]:obj}));assert.compareArray(calls,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});"# = some true := by kernel_rfl

theorem duplicate : checked r#"const base={year:1998,month:12,month:10,day:31};[Infinity,-Infinity].forEach((inf)=>{["day","month"].forEach((prop)=>{["constrain","reject"].forEach((overflow)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:inf}, {overflow}),`${prop} property cannot be ${inf} (overflow ${overflow}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:obj}, {overflow}));assert.compareArray(calls,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});});"# = some false := by kernel_rfl

theorem priorError : checked r#"const base={year:1998,day:0};[Infinity,-Infinity].forEach((inf)=>{["month"].forEach((prop)=>{["constrain","reject"].forEach((overflow)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:inf}, {overflow}),`${prop} property cannot be ${inf} (overflow ${overflow}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:obj}, {overflow}));assert.compareArray(calls,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});});"# = some false := by kernel_rfl

theorem wrongKey : checked r#"const base={year:1998,month:12,day:31};[Infinity,-Infinity].forEach((inf)=>{["minute"].forEach((prop)=>{["constrain","reject"].forEach((overflow)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:inf}, {overflow}),`${prop} property cannot be ${inf} (overflow ${overflow}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:obj}, {overflow}));assert.compareArray(calls,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});});"# = some false := by kernel_rfl

theorem skipped : checked r#"const base={year:1998,month:12,day:31};[Infinity,-Infinity].forEach((inf)=>{["day","month"].forEach((prop)=>{["constrain","reject"].forEach((overflow)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:inf}, {overflow}),`${prop} property cannot be ${inf} (overflow ${overflow}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:inf}, {overflow}));assert.compareArray(calls,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});});"# = none := by kernel_rfl

theorem wrongOrder : checked r#"const base={year:1998,month:12,day:31};[Infinity,-Infinity].forEach((inf)=>{["day","month"].forEach((prop)=>{["constrain","reject"].forEach((overflow)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:inf}, {overflow}),`${prop} property cannot be ${inf} (overflow ${overflow}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:obj}, {overflow}));assert.compareArray(calls,[`call ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});});"# = none := by kernel_rfl

theorem shifted : checked r#"const other=new Temporal.PlainDate(1998,12,31);const base={year:1998,month:12,day:31};[Infinity,-Infinity].forEach((inf)=>{["day","month"].forEach((prop)=>{assert.throws(RangeError,()=>Temporal.PlainDate.compare({...base,[prop]:inf},other),`${prop} property cannot be ${inf}`);assert.throws(RangeError,()=>Temporal.PlainDate.compare(other,{...base,[prop]:inf}),`${prop} property cannot be ${inf}`);const calls1=[];const obj1=TemporalHelpers.toPrimitiveObserver(calls1,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.compare({...base,[prop]:obj1},other));assert.compareArray(calls1,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");const calls2=[];const obj2=TemporalHelpers.toPrimitiveObserver(calls1,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.compare(other,{...base,[prop]:obj2}));assert.compareArray(calls2,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});"# = none := by kernel_rfl

theorem withoutBase : checked r#"const base={year:1998,month:12,day:31};[Infinity,-Infinity].forEach((inf)=>{["day","month"].forEach((prop)=>{["constrain","reject"].forEach((overflow)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from({[prop]:inf}, {overflow}),`${prop} property cannot be ${inf} (overflow ${overflow}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:obj}, {overflow}));assert.compareArray(calls,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});});"# = none := by kernel_rfl

theorem wrongOperand : checked r#"const other=new Temporal.PlainDate(1998,12,31);const base={year:1998,month:12,day:31};[Infinity,-Infinity].forEach((inf)=>{["day","month"].forEach((prop)=>{assert.throws(RangeError,()=>Temporal.PlainDate.compare({...base,[prop]:inf},other),`${prop} property cannot be ${inf}`);assert.throws(RangeError,()=>Temporal.PlainDate.compare(instance,{...base,[prop]:inf}),`${prop} property cannot be ${inf}`);const calls1=[];const obj1=TemporalHelpers.toPrimitiveObserver(calls1,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.compare({...base,[prop]:obj1},other));assert.compareArray(calls1,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");const calls2=[];const obj2=TemporalHelpers.toPrimitiveObserver(calls2,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.compare(other,{...base,[prop]:obj2}));assert.compareArray(calls2,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});"# = none := by kernel_rfl

theorem spreadTrivia : checked r#"const base={year:1998,month:12,day:31};[Infinity,-Infinity].forEach((inf)=>{["day","month"].forEach((prop)=>{["constrain","reject"].forEach((overflow)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from({. . .base,[prop]:inf}, {overflow}),`${prop} property cannot be ${inf} (overflow ${overflow}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,prop);assert.throws(RangeError,()=>Temporal.PlainDate.from({...base,[prop]:obj}, {overflow}));assert.compareArray(calls,[`get ${prop}.valueOf`,`call ${prop}.valueOf`],"it fails after fetching the primitive value");});});});"# = none := by kernel_rfl

theorem trailing : checked r#"const instance=new Temporal.PlainYearMonth(2012,3);[Infinity,-Infinity].forEach((inf)=>{assert.throws(RangeError,()=>instance.toPlainDate({day:inf}),`day property cannot be ${inf}`);const calls=[];const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,"day");assert.throws(RangeError,()=>instance.toPlainDate({day:obj}));assert.compareArray(calls,["get day.valueOf","call day.valueOf"],"it fails after fetching the primitive value");});void 0;"# = none := by kernel_rfl

end JsProof.Test262.TemporalInfinity.Controls

#print axioms JsProof.Test262.TemporalInfinity.Sign.notFinite
#print axioms JsProof.Test262.TemporalInfinity.Holds.same
#print axioms JsProof.Test262.TemporalInfinity.Holds.other
#print axioms JsProof.Test262.TemporalInfinity.fetch
#print axioms JsProof.Test262.TemporalInfinity.probe
#print axioms JsProof.Test262.TemporalInfinity.convert
#print axioms JsProof.Test262.TemporalInfinity.Convert.exact
#print axioms JsProof.Test262.TemporalInfinity.Checked.nonempty
#print axioms JsProof.Test262.TemporalInfinity.checked
#print axioms JsProof.Test262.TemporalInfinity.setup
#print axioms JsProof.Test262.TemporalInfinity.argument
#print axioms JsProof.Test262.TemporalInfinity.prior
#print axioms JsProof.Test262.TemporalInfinity.attempt
#print axioms JsProof.Test262.TemporalInfinity.elements
#print axioms JsProof.Test262.TemporalInfinity.loop
#print axioms JsProof.Test262.TemporalInfinity.keys
#print axioms JsProof.Test262.TemporalInfinity.verified
#print axioms JsProof.Test262.TemporalInfinity.realized
#print axioms JsProof.Test262.TemporalInfinity.pass
#print axioms JsProof.Test262.TemporalInfinity.Controls.plain
#print axioms JsProof.Test262.TemporalInfinity.Controls.paired
#print axioms JsProof.Test262.TemporalInfinity.Controls.explicitDay
#print axioms JsProof.Test262.TemporalInfinity.Controls.optionalMode
#print axioms JsProof.Test262.TemporalInfinity.Controls.zoned
#print axioms JsProof.Test262.TemporalInfinity.Controls.duplicate
#print axioms JsProof.Test262.TemporalInfinity.Controls.priorError
#print axioms JsProof.Test262.TemporalInfinity.Controls.wrongKey
#print axioms JsProof.Test262.TemporalInfinity.Controls.skipped
#print axioms JsProof.Test262.TemporalInfinity.Controls.wrongOrder
#print axioms JsProof.Test262.TemporalInfinity.Controls.shifted
#print axioms JsProof.Test262.TemporalInfinity.Controls.withoutBase
#print axioms JsProof.Test262.TemporalInfinity.Controls.wrongOperand
#print axioms JsProof.Test262.TemporalInfinity.Controls.spreadTrivia
#print axioms JsProof.Test262.TemporalInfinity.Controls.trailing
