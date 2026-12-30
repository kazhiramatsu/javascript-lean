import Test262TemporalTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalTarget.Examples
open Objects.Temporal

def passes (helpers : Bool) (s : String) := ((lexAll s).toOption.bind parse).any (check helpers)

example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'prototype',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.PlainTime,[2,4],newTarget);});" = true := by kernel_rfl
example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'prototype',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.PlainDate,[2024,2,29],newTarget);});" = true := by kernel_rfl
example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'prototype',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.Duration,[],newTarget);});" = true := by kernel_rfl
example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'prototype',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.ZonedDateTime,[66n,'UTC'],newTarget);});" = true := by kernel_rfl
example : passes false "class CustomInstant extends Temporal.Instant{}const instance=new CustomInstant(98765n);assert.sameValue(instance.epochNanoseconds,98765n);assert.sameValue(Object.getPrototypeOf(instance),CustomInstant.prototype);assert(instance instanceof CustomInstant);assert(instance instanceof Temporal.Instant);" = true := by kernel_rfl
example : passes false "class CustomZonedDateTime extends Temporal.ZonedDateTime{}const instance=new CustomZonedDateTime(-321n,'UTC');assert.sameValue(instance.epochNanoseconds,-321n);assert.sameValue(Object.getPrototypeOf(instance),CustomZonedDateTime.prototype);assert(instance instanceof CustomZonedDateTime);assert(instance instanceof Temporal.ZonedDateTime);" = true := by kernel_rfl
example : passes true "class CustomPlainDate extends Temporal.PlainDate{}const instance=new CustomPlainDate(1999,11,12);TemporalHelpers.assertPlainDate(instance,1999,11,'M11',12);assert.sameValue(Object.getPrototypeOf(instance),CustomPlainDate.prototype);assert(instance instanceof CustomPlainDate);assert(instance instanceof Temporal.PlainDate);" = true := by kernel_rfl
example : passes true "class CustomPlainTime extends Temporal.PlainTime{}const instance=new CustomPlainTime(3,4);TemporalHelpers.assertPlainTime(instance,3,4,0,0,0,0);assert.sameValue(Object.getPrototypeOf(instance),CustomPlainTime.prototype);assert(instance instanceof CustomPlainTime);assert(instance instanceof Temporal.PlainTime);" = true := by kernel_rfl
example : passes true "class CustomDuration extends Temporal.Duration{}const instance=new CustomDuration(1,2,3);TemporalHelpers.assertDuration(instance,1,2,3,0,0,0,0,0,0,0);assert.sameValue(Object.getPrototypeOf(instance),CustomDuration.prototype);assert(instance instanceof CustomDuration);assert(instance instanceof Temporal.Duration);" = true := by kernel_rfl
example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'prototype',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.Instant,[42],newTarget);});" = false := by kernel_rfl
example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'prototype',{get(){throw\nnew Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.PlainTime,[2,4],newTarget);});" = false := by kernel_rfl
example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'prototype',{set(x){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.PlainTime,[2,4],newTarget);});" = false := by kernel_rfl
example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'proto',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.PlainTime,[2,4],newTarget);});" = false := by kernel_rfl
example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'prototype',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.PlainTime,[2,4],other);});" = false := by kernel_rfl
example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'prototype',{get(){throw new TypeError();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.PlainTime,[2,4],newTarget);});" = false := by kernel_rfl
example : passes false "var newTarget=Object.defineProperty(function () {}.bind(),'prototype',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(Temporal.PlainDate,[2023,2,29],newTarget);});" = false := by kernel_rfl
example : passes false "class CustomInstant extends Temporal.Instant{}const instance=new CustomInstant(1n);assert.sameValue(instance.epochNanoseconds,98765n);assert.sameValue(Object.getPrototypeOf(instance),CustomInstant.prototype);assert(instance instanceof CustomInstant);assert(instance instanceof Temporal.Instant);" = false := by kernel_rfl
example : passes false "class CustomInstant extends Temporal.Instant{}const instance=new CustomInstant(98765n);assert.sameValue(instance.epochNanoseconds,98765n);assert.sameValue(Object.getPrototypeOf(instance),Temporal.Instant.prototype);assert(instance instanceof CustomInstant);assert(instance instanceof Temporal.Instant);" = false := by kernel_rfl
example : passes false "class CustomInstant extends Temporal.Instant{}const instance=new CustomInstant(98765n);assert.sameValue(instance.epochNanoseconds,98765n);assert.sameValue(Object.getPrototypeOf(instance),CustomInstant.prototype);assert(instance instanceof CustomInstant);assert(instance instanceof CustomInstant);" = false := by kernel_rfl
example : passes false "class CustomPlainDate extends Temporal.PlainDate{}const instance=new CustomPlainDate(1999,11,12);TemporalHelpers.assertPlainDate(instance,1999,11,'M11',12);assert.sameValue(Object.getPrototypeOf(instance),CustomPlainDate.prototype);assert(instance instanceof CustomPlainDate);assert(instance instanceof Temporal.PlainDate);" = false := by kernel_rfl
example : passes true "class CustomInstant extends Temporal.Instant{}const instance=new CustomInstant(98765n);assert.sameValue(instance.epochNanoseconds,98765n);assert.sameValue(Object.getPrototypeOf(instance),CustomInstant.prototype);assert(instance instanceof CustomInstant);assert(instance instanceof Temporal.Instant);" = false := by kernel_rfl
example : passes true "class CustomPlainTime extends Temporal.PlainTime{}const instance=new CustomPlainTime(3,4);TemporalHelpers.assertPlainTime(instance,3,4,-0,0,0,0);assert.sameValue(Object.getPrototypeOf(instance),CustomPlainTime.prototype);assert(instance instanceof CustomPlainTime);assert(instance instanceof Temporal.PlainTime);" = false := by kernel_rfl
example : passes true "class CustomPlainDate extends Temporal.PlainDate{}const instance=new CustomPlainDate(1999,11,12);TemporalHelpers.assertPlainDate(instance,1999,11,'M12',12);assert.sameValue(Object.getPrototypeOf(instance),CustomPlainDate.prototype);assert(instance instanceof CustomPlainDate);assert(instance instanceof Temporal.PlainDate);" = false := by kernel_rfl
example : passes true "class CustomDuration extends Temporal.Duration{}const instance=new Temporal.Duration(1,2,3);TemporalHelpers.assertDuration(instance,1,2,3,0,0,0,0,0,0,0);assert.sameValue(Object.getPrototypeOf(instance),CustomDuration.prototype);assert(instance instanceof CustomDuration);assert(instance instanceof Temporal.Duration);" = false := by kernel_rfl
example : passes false "class CustomZonedDateTime extends Temporal.ZonedDateTime{}const instance=new CustomZonedDateTime(-321n,'UTC');assert.sameValue(instance.epochNanoseconds,-321n);assert.sameValue(Object.getPrototypeOf(instance),CustomZonedDateTime.prototype);assert(instance instanceof CustomZonedDateTime);assert(instance instanceof Temporal.ZonedDateTime);;" = false := by kernel_rfl

end JsProof.Test262.TemporalTarget.Examples

#print axioms JsProof.Objects.Temporal.Target.propagated
#print axioms JsProof.Objects.Temporal.Target.no_instance
#print axioms JsProof.Objects.Temporal.Target.created
#print axioms JsProof.Objects.Temporal.Target.selected
#print axioms JsProof.Objects.Temporal.Target.parentOf
#print axioms JsProof.Objects.Temporal.Target.instance_of
#print axioms JsProof.Objects.Temporal.Target.grow_class
#print axioms JsProof.Objects.Temporal.Target.BaseSlot.kept
#print axioms JsProof.Objects.Temporal.Target.BaseSlot.read
#print axioms JsProof.Objects.Temporal.Target.Class.slot
#print axioms JsProof.Objects.Temporal.Target.derived
#print axioms JsProof.Objects.Temporal.Target.prepare
#print axioms JsProof.Objects.Temporal.Target.enabled
#print axioms JsProof.Objects.Temporal.Target.getter
#print axioms JsProof.Objects.Temporal.Target.reflects
#print axioms JsProof.Test262.TemporalTarget.Live.kept
#print axioms JsProof.Test262.TemporalTarget.Live.resolved
#print axioms JsProof.Test262.TemporalTarget.available
#print axioms JsProof.Test262.TemporalTarget.subclass
#print axioms JsProof.Test262.TemporalTarget.caught
#print axioms JsProof.Test262.TemporalTarget.abrupt
#print axioms JsProof.Test262.TemporalTarget.execute
#print axioms JsProof.Test262.TemporalTarget.verified
#print axioms JsProof.Test262.TemporalTarget.realized

#print axioms JsProof.Test262.TemporalTarget.prove
