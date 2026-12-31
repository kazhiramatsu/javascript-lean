import Test262TemporalSubsecondShift
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalSubsecondShift.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const pdt1=new Temporal.PlainDateTime(1970,1,1);\nTemporalHelpers.assertPlainDateTime(pdt1.subtract(Temporal.Duration.from({microseconds:Number.MAX_SAFE_INTEGER})),1684,7,\"M07\",28,0,12,25,259,9,0);\nTemporalHelpers.assertPlainDateTime(pdt1.subtract(Temporal.Duration.from({microseconds:Number.MIN_SAFE_INTEGER})),2255,6,\"M06\",5,23,47,34,740,991,0);\nTemporalHelpers.assertPlainDateTime(pdt1.subtract(Temporal.Duration.from({nanoseconds:Number.MAX_SAFE_INTEGER})),1969,9,\"M09\",18,18,0,0,745,259,9);\nTemporalHelpers.assertPlainDateTime(pdt1.subtract(Temporal.Duration.from({nanoseconds:Number.MIN_SAFE_INTEGER})),1970,4,\"M04\",15,5,59,59,254,740,991);\nassert.throws(RangeError,()=>pdt1.subtract(Temporal.Duration.from({milliseconds:Number.MAX_SAFE_INTEGER})));\nassert.throws(RangeError,()=>pdt1.subtract(Temporal.Duration.from({milliseconds:Number.MIN_SAFE_INTEGER})));\nassert.throws(RangeError,()=>pdt1.subtract(Temporal.Duration.from({seconds:Number.MAX_SAFE_INTEGER})));\nassert.throws(RangeError,()=>pdt1.subtract(Temporal.Duration.from({seconds:Number.MIN_SAFE_INTEGER})));\nconst bigNumber=18014398509481984;\nTemporalHelpers.assertPlainDateTime(pdt1.subtract(Temporal.Duration.from({microseconds:bigNumber})),1399,2,\"M02\",23,0,24,50,518,16,0);\nTemporalHelpers.assertPlainDateTime(pdt1.subtract(Temporal.Duration.from({microseconds:-bigNumber})),2540,11,\"M11\",7,23,35,9,481,984,0);\nTemporalHelpers.assertPlainDateTime(pdt1.subtract(Temporal.Duration.from({nanoseconds:bigNumber})),1969,6,\"M06\",6,12,0,1,490,518,16);\nTemporalHelpers.assertPlainDateTime(pdt1.subtract(Temporal.Duration.from({nanoseconds:-bigNumber})),1970,7,\"M07\",28,11,59,58,509,481,984);\nassert.throws(RangeError,()=>pdt1.subtract(Temporal.Duration.from({milliseconds:bigNumber})));\nassert.throws(RangeError,()=>pdt1.subtract(Temporal.Duration.from({milliseconds:-bigNumber})));\nconst pdt2=new Temporal.PlainDateTime(1970,1,1);\nTemporalHelpers.assertPlainDateTime(pdt2.subtract(Temporal.Duration.from({microseconds:bigNumber})),1399,2,\"M02\",23,0,24,50,518,16,0);\nTemporalHelpers.assertPlainDateTime(pdt2.subtract(Temporal.Duration.from({microseconds:-bigNumber})),2540,11,\"M11\",7,23,35,9,481,984,0);\nTemporalHelpers.assertPlainDateTime(pdt2.subtract(Temporal.Duration.from({nanoseconds:bigNumber})),1969,6,\"M06\",6,12,0,1,490,518,16);\nTemporalHelpers.assertPlainDateTime(pdt2.subtract(Temporal.Duration.from({nanoseconds:-bigNumber})),1970,7,\"M07\",28,11,59,58,509,481,984);\nassert.throws(RangeError,()=>pdt2.subtract(Temporal.Duration.from({milliseconds:bigNumber})));\nassert.throws(RangeError,()=>pdt2.subtract(Temporal.Duration.from({milliseconds:-bigNumber})));\n" = true := by kernel_rfl


open SubsecondShift

private def maxTerm : Term := ⟨.milli,.safe false⟩
private def safeNanos : Term := ⟨.nano,.safe true⟩
private def localNanos : Term := ⟨.nano,.localValue false⟩
private def validBig : Nat := 18014398509481984

example : accept validBig false (.instant 0) ⟨maxTerm,none⟩ = true := by kernel_rfl
example : accept validBig false (.time {}) ⟨maxTerm,none⟩ = false := by kernel_rfl
example : accept validBig true (.instant 0)
    ⟨safeNanos,some (.epoch 9007199254740991)⟩ = true := by kernel_rfl
example : accept validBig false (.zonedUTC 0)
    ⟨localNanos,some (.epoch 18014398509481985)⟩ = false := by kernel_rfl
example : supports localNanos (validBig+1) false = false := by kernel_rfl
example : safeOnly ⟨localNanos,none⟩ = false := by kernel_rfl
example : agrees 0 (.instant limit) none = false := by kernel_rfl
example : agrees 1 (.zonedUTC limit) none = true := by kernel_rfl
example : agrees (-1) (.instant (-limit)) none = true := by kernel_rfl
example : agrees 1 (.time {}) (some (.fields .time
    [.integer 0,.integer 0,.integer 0,.integer 0,.integer 0,.integer 0])) = false := by kernel_rfl
example : (lexAll "0_5").toOption.isSome = false := by kernel_rfl
example : accepts "const i1=new Temporal.Instant(0n);" = false := by kernel_rfl

end JsProof.Test262.TemporalSubsecondShift.Examples

#print axioms JsProof.Objects.Temporal.SubsecondShift.Scale.total
#print axioms JsProof.Objects.Temporal.SubsecondShift.Scale.timeOnly
#print axioms JsProof.Objects.Temporal.SubsecondShift.span
#print axioms JsProof.Objects.Temporal.SubsecondShift.Span.bounded
#print axioms JsProof.Objects.Temporal.SubsecondShift.signedUnits
#print axioms JsProof.Objects.Temporal.SubsecondShift.exactInput
#print axioms JsProof.Objects.Temporal.SubsecondShift.epoch_over
#print axioms JsProof.Objects.Temporal.SubsecondShift.outside
#print axioms JsProof.Objects.Temporal.SubsecondShift.arrives
#print axioms JsProof.Objects.Temporal.SubsecondShift.Arrives.valid
#print axioms JsProof.Objects.Temporal.SubsecondShift.Arrives.family
#print axioms JsProof.Objects.Temporal.SubsecondShift.Arrives.within
#print axioms JsProof.Test262.TemporalSubsecondShift.success
#print axioms JsProof.Test262.TemporalSubsecondShift.exclusive
#print axioms JsProof.Test262.TemporalSubsecondShift.known
#print axioms JsProof.Test262.TemporalSubsecondShift.checked
#print axioms JsProof.Test262.TemporalSubsecondShift.Context.keep
#print axioms JsProof.Test262.TemporalSubsecondShift.Example.ambient
#print axioms JsProof.Test262.TemporalSubsecondShift.Example.context
#print axioms JsProof.Test262.TemporalSubsecondShift.locals
#print axioms JsProof.Test262.TemporalSubsecondShift.content
#print axioms JsProof.Test262.TemporalSubsecondShift.present
#print axioms JsProof.Test262.TemporalSubsecondShift.source
#print axioms JsProof.Test262.TemporalSubsecondShift.access
#print axioms JsProof.Test262.TemporalSubsecondShift.factory
#print axioms JsProof.Test262.TemporalSubsecondShift.sign
#print axioms JsProof.Test262.TemporalSubsecondShift.invoke
#print axioms JsProof.Test262.TemporalSubsecondShift.finish
#print axioms JsProof.Test262.TemporalSubsecondShift.Enabled.more
#print axioms JsProof.Test262.TemporalSubsecondShift.run
#print axioms JsProof.Test262.TemporalSubsecondShift.trace
#print axioms JsProof.Test262.TemporalSubsecondShift.bind
#print axioms JsProof.Test262.TemporalSubsecondShift.verified
#print axioms JsProof.Test262.TemporalSubsecondShift.realized

#print axioms JsProof.Test262.TemporalSubsecondShift.prove
