import Test262Uint8Encode
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.Uint8Encode.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Uint8Text
open BufferSlots.Read (ascii)

def read (src : String) : Option Program := (lex src).toOption.bind parse

def result (src : String) := (read src).map approved

def hooks : Effects := ⟨3,ascii "base64url",0,[251,255,0],ascii "base64url",ascii "-_8A",1,
  1,254,ascii "base64",ascii "/g==",254⟩

example : read "assert.throws(TypeError, function(){(new Uint8Array(3)).toBase64({alphabet:Object(\"base64url\")});});\nvar toStringCalls=0; var throwyToString={toString:function(){toStringCalls += 1; throw new Test262Error(\"toString called on alphabet value\");}};\nassert.throws(TypeError,function(){(new Uint8Array(3)).toBase64({alphabet:throwyToString});});assert.sameValue(toStringCalls,0);\nvar alphabetAccesses=0;var base64UrlOptions={}; Object.defineProperty(base64UrlOptions,\"alphabet\",{get:function(){alphabetAccesses += 1; return \"base64url\";}});\nassert.sameValue((new Uint8Array([251,255,0])).toBase64(base64UrlOptions),\"-_8A\"); assert.sameValue(alphabetAccesses,1);\nvar array=new Uint8Array([1]);var receiverMutatingOptions={};Object.defineProperty(receiverMutatingOptions,\"alphabet\",{get:function(){array[0]=254;return \"base64\";}});\nvar result=array.toBase64(receiverMutatingOptions);assert.sameValue(result,\"/g==\");assert.sameValue(array[0],254);" = some (.effects hooks) := by kernel_rfl
example : Runs (.effects hooks) := approved_iff.mp (by kernel_rfl)
example : result "assert.sameValue((new Uint8Array([251,255,0])).toBase64({ alphabet:\"base64url\"}),\"-_8A\");assert.sameValue((new Uint8Array([1])).toBase64({omitPadding:1}),\"AQ\");assert.throws(TypeError,function(){(new Uint8Array([0])).toBase64({alphabet:\"wrong\"});});" = some true := by kernel_rfl
example : approved (.plain []) = false := by kernel_rfl
example : approved (.effects {hooks with reads := 2}) = false := by kernel_rfl
example : approved (.effects {hooks with stringCalls := 1}) = false := by kernel_rfl
example : approved (.effects {hooks with inspected := 1}) = false := by kernel_rfl
example : approved (.effects {hooks with finalText := ascii "AQ=="}) = false := by kernel_rfl
example : approved (.effects {hooks with result := ascii "+/8A"}) = false := by kernel_rfl
example : approved (.effects {hooks with count := 4097}) = false := by kernel_rfl

example : Base64.encode false false [] = ascii "" := by kernel_rfl
example : Base64.encode false false [0] = ascii "AA==" := by kernel_rfl
example : Base64.encode false false [1] = ascii "AQ==" := by kernel_rfl
example : Base64.encode false false [15,255] = ascii "D/8=" := by kernel_rfl
example : Base64.encode false false [251,255,0] = ascii "+/8A" := by kernel_rfl
example : Base64.encode false false [251,255,0,1] = ascii "+/8AAQ==" := by kernel_rfl
example : Base64.encode false false [251,255,0,1,2] = ascii "+/8AAQI=" := by kernel_rfl
example : Base64.encode true false [254] = ascii "_g==" := by kernel_rfl
example : Base64.encode true true [254] = ascii "_g" := by kernel_rfl
example : Base64.encode true true [255,255] = ascii "__8" := by kernel_rfl
example : Base64.encode false true [255,255] = ascii "//8" := by kernel_rfl
example : Base64.digit true 43 = none := by kernel_rfl
example : Base64.digit false 45 = none := by kernel_rfl
example : Base64.digit false 61 = none := by kernel_rfl
example : Base64.digit true 65535 = none := by kernel_rfl
example : Base64.digit false 0 = none := by kernel_rfl
example : Base64.digit true 95 = some 63 := by kernel_rfl
example : Base64.digit false 47 = some 63 := by kernel_rfl
#guard read "assert.sameValue((new Uint8Array([251,255,0])).toBase64({ alphabet:\"base64url\"}),\"-_8A\");assert.sameValue((new Uint8Array([1])).toBase64({omitPadding:1}),\"AQ\");assert.throws(TypeError,function(){(new Uint8Array([0])).toBase64({alphabet:\"wrong\"});});x;" == none
#guard read "assert.sameValue((new Uint8Array([256,255,0])).toBase64({ alphabet:\"base64url\"}),\"-_8A\");assert.sameValue((new Uint8Array([1])).toBase64({omitPadding:1}),\"AQ\");assert.throws(TypeError,function(){(new Uint8Array([0])).toBase64({alphabet:\"wrong\"});});" == none
#guard read "assert.sameValue((new Uint8Array([251,255,0])).toBase64({ alphabet:\"base64url\"}),\"-_8A\");assert.sameValue((new Uint8Array([1])).toBase64({omitPadding:1,omitPadding:0}),\"AQ\");assert.throws(TypeError,function(){(new Uint8Array([0])).toBase64({alphabet:\"wrong\"});});" == none
#guard read "assert.sameValue((new Uint8Array([251,255,0])).toBase64({ alphabet:\"base64url\"}),\"-_8A\");assert.sameValue((new Uint8Array([1])).toBase64({omittedPadding:1}),\"AQ\");assert.throws(TypeError,function(){(new Uint8Array([0])).toBase64({alphabet:\"wrong\"});});" == none
#guard read "assert.sameValue((new Int8Array([251,255,0])).toBase64({ alphabet:\"base64url\"}),\"-_8A\");assert.sameValue((new Uint8Array([1])).toBase64({omitPadding:1}),\"AQ\");assert.throws(TypeError,function(){(new Uint8Array([0])).toBase64({alphabet:\"wrong\"});});" == none
#guard read "assert.sameValue((new Uint8Array([251,255,0])).toBase64({ alphabet:\"base64url\"}),\"-_8A\");assert.sameValue((new Uint8Array([1])).toBase64({omitPadding:1}),\"AQ\");assert.throws(RangeError,function(){(new Uint8Array([0])).toBase64({alphabet:\"wrong\"});});" == none
#guard read "assert.throws(TypeError, function(){(new Uint8Array(3)).toBase64({alphabet:Object(\"base64url\")});});\nvar toStringCalls=0; var throwyToString={toString:function(){toStringCalls += 1; throw\nnew Test262Error(\"toString called on alphabet value\");}};\nassert.throws(TypeError,function(){(new Uint8Array(3)).toBase64({alphabet:throwyToString});});assert.sameValue(toStringCalls,0);\nvar alphabetAccesses=0;var base64UrlOptions={}; Object.defineProperty(base64UrlOptions,\"alphabet\",{get:function(){alphabetAccesses += 1; return \"base64url\";}});\nassert.sameValue((new Uint8Array([251,255,0])).toBase64(base64UrlOptions),\"-_8A\"); assert.sameValue(alphabetAccesses,1);\nvar array=new Uint8Array([1]);var receiverMutatingOptions={};Object.defineProperty(receiverMutatingOptions,\"alphabet\",{get:function(){array[0]=254;return \"base64\";}});\nvar result=array.toBase64(receiverMutatingOptions);assert.sameValue(result,\"/g==\");assert.sameValue(array[0],254);" == none
#guard read "assert.throws(TypeError, function(){(new Uint8Array(3)).toBase64({alphabet:Object(\"base64url\")});});\nvar toStringCalls=0; var throwyToString={toString:function(){toStringCalls += 1; throw new Test262Error(\"toString called on alphabet value\");}};\nassert.throws(TypeError,function(){(new Uint8Array(3)).toBase64({alphabet:throwyToString});});assert.sameValue(toStringCalls,0);\nvar alphabetAccesses=0;var base64UrlOptions={}; Object.defineProperty(base64UrlOptions,\"alphabet\",{get:function(){alphabetAccesses += 1; return \"base64url\";}});\nassert.sameValue((new Uint8Array([251,255,0])).toBase64(base64UrlOptions),\"-_8A\"); assert.sameValue(alphabetAccesses,1);\nvar array=new Uint8Array([1]);var receiverMutatingOptions={};Object.defineProperty(receiverMutatingOptions,\"alphabet\",{get:function(){array[0]=254;return\n\"base64\";}});\nvar result=array.toBase64(receiverMutatingOptions);assert.sameValue(result,\"/g==\");assert.sameValue(array[0],254);" == none
#guard read "assert.throws(TypeError, function(){(new Uint8Array(3)).toBase64({alphabet:Object(\"base64url\")});});\nvar toStringCalls=0; var throwyToString={toString:function(){toStringCalls += 1; throw new Test262Error(\"toString called on alphabet value\");}};\nassert.throws(TypeError,function(){(new Uint8Array(3)).toBase64({alphabet:throwyToString});});assert.sameValue(toStringCalls,0);\nvar alphabetAccesses=0;var base64UrlOptions={}; Object.defineProperty(base64UrlOptions,\"alphabet\",{get:function(){alphabetAccesses += 1; return \"base64url\";}});\nassert.sameValue((new Uint8Array([251,255,0])).toBase64(base64UrlOptions),\"-_8A\"); assert.sameValue(alphabetAccesses,1);\nvar array=new Uint8Array([1]);var receiverMutatingOptions={};Object.defineProperty(receiverMutatingOptions,\"alphabet\",{get:function(){array[1]=254;return \"base64\";}});\nvar result=array.toBase64(receiverMutatingOptions);assert.sameValue(result,\"/g==\");assert.sameValue(array[0],254);" == none
#guard read "assert.throws(TypeError, function(){(new Uint8Array(3)).toBase64({alphabet:Object(\"base64url\")});});\nvar toStringCalls=0; var throwyToString={toString:function(){toStringCalls += 2; throw new Test262Error(\"toString called on alphabet value\");}};\nassert.throws(TypeError,function(){(new Uint8Array(3)).toBase64({alphabet:throwyToString});});assert.sameValue(toStringCalls,0);\nvar alphabetAccesses=0;var base64UrlOptions={}; Object.defineProperty(base64UrlOptions,\"alphabet\",{get:function(){alphabetAccesses += 1; return \"base64url\";}});\nassert.sameValue((new Uint8Array([251,255,0])).toBase64(base64UrlOptions),\"-_8A\"); assert.sameValue(alphabetAccesses,1);\nvar array=new Uint8Array([1]);var receiverMutatingOptions={};Object.defineProperty(receiverMutatingOptions,\"alphabet\",{get:function(){array[0]=254;return \"base64\";}});\nvar result=array.toBase64(receiverMutatingOptions);assert.sameValue(result,\"/g==\");assert.sameValue(array[0],254);" == none
#guard read "assert.throws(TypeError, function(){(new Uint8Array(3)).toBase64({alphabet:Object(\"base64url\")});});\nvar toStringCalls=0; var throwyToString={toString:function(){toStringCalls += 1; throw new Test262Error(\"toString called on alphabet value\");}};\nassert.throws(TypeError,function(){(new Uint8Array(3)).toBase64({alphabet:throwyToString});});assert.sameValue(toStringCalls,0);\nvar alphabetAccesses=0;var base64UrlOptions={}; Object.defineProperty(base64UrlOptions,\"alphabet\",{get:function(){ return \"base64url\";}});\nassert.sameValue((new Uint8Array([251,255,0])).toBase64(base64UrlOptions),\"-_8A\"); assert.sameValue(alphabetAccesses,1);\nvar array=new Uint8Array([1]);var receiverMutatingOptions={};Object.defineProperty(receiverMutatingOptions,\"alphabet\",{get:function(){array[0]=254;return \"base64\";}});\nvar result=array.toBase64(receiverMutatingOptions);assert.sameValue(result,\"/g==\");assert.sameValue(array[0],254);" == none
#guard read "assert.throws(TypeError, function(){(new Uint8Array(3)).toBase64({alphabet:Object(\"base64url\")});});\nvar toStringCalls=0; var throwyToString={toString:function(){toStringCalls += 1; throw new Test262Error(\"toString called on alphabet value\");}};\nassert.throws(TypeError,function(){(new Uint8Array(3)).toBase64({alphabet:throwyToString});});assert.sameValue(toStringCalls,0);\nvar alphabetAccesses=0;var base64UrlOptions={}; Object.defineProperty(base64UrlOptions,\"alphabet\",{get:function(){alphabetAccesses += 1; return \"base64url\";}});\nassert.sameValue((new Uint8Array([251,255,0])).toBase64(base64UrlOptions),\"-_8A\"); assert.sameValue(alphabetReads,1);\nvar array=new Uint8Array([1]);var receiverMutatingOptions={};Object.defineProperty(receiverMutatingOptions,\"alphabet\",{get:function(){array[0]=254;return \"base64\";}});\nvar result=array.toBase64(receiverMutatingOptions);assert.sameValue(result,\"/g==\");assert.sameValue(array[0],254);" == none
#guard result "assert.sameValue((new Uint8Array([251,255,0])).toBase64({ alphabet:\"base64url\"}),\"+/8A\");assert.sameValue((new Uint8Array([1])).toBase64({omitPadding:1}),\"AQ\");assert.throws(TypeError,function(){(new Uint8Array([0])).toBase64({alphabet:\"wrong\"});});" == some false
#guard result "assert.sameValue((new Uint8Array([251,255,0])).toBase64({ alphabet:\"base64url\"}),\"-_8A\");assert.sameValue((new Uint8Array([1])).toBase64({omitPadding:1}),\"AQ\");assert.throws(TypeError,function(){(new Uint8Array([0])).toBase64({alphabet:\"base64\"});});" == some false
#guard result "assert.sameValue((new Uint8Array([251,255,0])).toBase64({ alphabet:\"base64url\"}),\"-_8A\");assert.sameValue((new Uint8Array([1])).toBase64({omitPadding:0}),\"AQ\");assert.throws(TypeError,function(){(new Uint8Array([0])).toBase64({alphabet:\"wrong\"});});" == some false
#guard result "assert.throws(TypeError, function(){(new Uint8Array(3)).toBase64({alphabet:Object(\"base64url\")});});\nvar toStringCalls=0; var throwyToString={toString:function(){toStringCalls += 1; throw new Test262Error(\"toString called on alphabet value\");}};\nassert.throws(TypeError,function(){(new Uint8Array(3)).toBase64({alphabet:throwyToString});});assert.sameValue(toStringCalls,0);\nvar alphabetAccesses=0;var base64UrlOptions={}; Object.defineProperty(base64UrlOptions,\"alphabet\",{get:function(){alphabetAccesses += 1; return \"base64url\";}});\nassert.sameValue((new Uint8Array([251,255,0])).toBase64(base64UrlOptions),\"-_8A\"); assert.sameValue(alphabetAccesses,1);\nvar array=new Uint8Array([1]);var receiverMutatingOptions={};Object.defineProperty(receiverMutatingOptions,\"alphabet\",{get:function(){array[0]=56;return \"base64\";}});\nvar result=array.toBase64(receiverMutatingOptions);assert.sameValue(result,\"/g==\");assert.sameValue(array[0],254);" == some false
#guard result "assert.throws(TypeError, function(){(new Uint8Array(3)).toBase64({alphabet:Object(\"base64url\")});});\nvar toStringCalls=0; var throwyToString={toString:function(){toStringCalls += 1; throw new Test262Error(\"toString called on alphabet value\");}};\nassert.throws(TypeError,function(){(new Uint8Array(3)).toBase64({alphabet:throwyToString});});assert.sameValue(toStringCalls,0);\nvar alphabetAccesses=0;var base64UrlOptions={}; Object.defineProperty(base64UrlOptions,\"alphabet\",{get:function(){alphabetAccesses += 1; return \"base64url\";}});\nassert.sameValue((new Uint8Array([251,255,0])).toBase64(base64UrlOptions),\"-_8A\"); assert.sameValue(alphabetAccesses,1);\nvar array=new Uint8Array([1]);var receiverMutatingOptions={};Object.defineProperty(receiverMutatingOptions,\"alphabet\",{get:function(){array[0]=254;return \"base64url\";}});\nvar result=array.toBase64(receiverMutatingOptions);assert.sameValue(result,\"/g==\");assert.sameValue(array[0],254);" == some false

end JsProof.Test262.Uint8Encode.Tests

#print axioms JsProof.Objects.Uint8Text.Base64.letter
#print axioms JsProof.Objects.Uint8Text.Base64.digit
#print axioms JsProof.Objects.Uint8Text.Base64.letter_ok
#print axioms JsProof.Objects.Uint8Text.Base64.inverse
#print axioms JsProof.Objects.Uint8Text.Base64.digit_iff
#print axioms JsProof.Objects.Uint8Text.Base64.unique
#print axioms JsProof.Objects.Uint8Text.Base64.first
#print axioms JsProof.Objects.Uint8Text.Base64.second
#print axioms JsProof.Objects.Uint8Text.Base64.third
#print axioms JsProof.Objects.Uint8Text.Base64.fourth
#print axioms JsProof.Objects.Uint8Text.Base64.high
#print axioms JsProof.Objects.Uint8Text.Base64.middle
#print axioms JsProof.Objects.Uint8Text.Base64.low
#print axioms JsProof.Objects.Uint8Text.Base64.first_bound
#print axioms JsProof.Objects.Uint8Text.Base64.second_bound
#print axioms JsProof.Objects.Uint8Text.Base64.third_bound
#print axioms JsProof.Objects.Uint8Text.Base64.fourth_bound
#print axioms JsProof.Objects.Uint8Text.Base64.high_bound
#print axioms JsProof.Objects.Uint8Text.Base64.middle_bound
#print axioms JsProof.Objects.Uint8Text.Base64.low_bound
#print axioms JsProof.Objects.Uint8Text.Base64.high_first
#print axioms JsProof.Objects.Uint8Text.Base64.mid_second
#print axioms JsProof.Objects.Uint8Text.Base64.low_third
#print axioms JsProof.Objects.Uint8Text.Base64.first_high
#print axioms JsProof.Objects.Uint8Text.Base64.second_mid
#print axioms JsProof.Objects.Uint8Text.Base64.third_low
#print axioms JsProof.Objects.Uint8Text.Base64.fourth_low
#print axioms JsProof.Objects.Uint8Text.Base64.zero_final_two
#print axioms JsProof.Objects.Uint8Text.Base64.zero_final_three
#print axioms JsProof.Objects.Uint8Text.Base64.pad
#print axioms JsProof.Objects.Uint8Text.Base64.encode
#print axioms JsProof.Objects.Uint8Text.Base64.Encodes
#print axioms JsProof.Objects.Uint8Text.Base64.encoded
#print axioms JsProof.Objects.Uint8Text.Base64.second_final
#print axioms JsProof.Objects.Uint8Text.Base64.third_final
#print axioms JsProof.Objects.Uint8Text.Base64.Encodes.exact
#print axioms JsProof.Objects.Uint8Text.Base64.encode_iff
#print axioms JsProof.Test262.Uint8Encode.Field
#print axioms JsProof.Test262.Uint8Encode.Field.value
#print axioms JsProof.Test262.Uint8Encode.Field.property
#print axioms JsProof.Test262.Uint8Encode.Fields
#print axioms JsProof.Test262.Uint8Encode.Options
#print axioms JsProof.Test262.Uint8Encode.argument
#print axioms JsProof.Test262.Uint8Encode.descriptor
#print axioms JsProof.Test262.Uint8Encode.Memory
#print axioms JsProof.Test262.Uint8Encode.initial
#print axioms JsProof.Test262.Uint8Encode.written
#print axioms JsProof.Test262.Uint8Encode.invoke
#print axioms JsProof.Test262.Uint8Encode.realm
#print axioms JsProof.Test262.Uint8Encode.enter
#print axioms JsProof.Test262.Uint8Encode.Entry
#print axioms JsProof.Test262.Uint8Encode.enter_iff
#print axioms JsProof.Test262.Uint8Encode.receiver
#print axioms JsProof.Test262.Uint8Encode.no_to_string
#print axioms JsProof.Test262.Uint8Encode.write_called
#print axioms JsProof.Test262.Uint8Encode.valid
#print axioms JsProof.Test262.Uint8Encode.valid_iff
#print axioms JsProof.Test262.Uint8Encode.valid_bytes
#print axioms JsProof.Test262.Uint8Encode.url
#print axioms JsProof.Test262.Uint8Encode.Probe
#print axioms JsProof.Test262.Uint8Encode.witness
#print axioms JsProof.Test262.Uint8Encode.Output
#print axioms JsProof.Test262.Uint8Encode.matchesOutput
#print axioms JsProof.Test262.Uint8Encode.matches_iff
#print axioms JsProof.Test262.Uint8Encode.Probe.passes
#print axioms JsProof.Test262.Uint8Encode.Recorded
#print axioms JsProof.Test262.Uint8Encode.recorded_iff
#print axioms JsProof.Test262.Uint8Encode.Recorded.source
#print axioms JsProof.Test262.Uint8Encode.Recorded.encoded
#print axioms JsProof.Test262.Uint8Encode.literal
#print axioms JsProof.Test262.Uint8Encode.Effects
#print axioms JsProof.Test262.Uint8Encode.opt
#print axioms JsProof.Test262.Uint8Encode.Effects.last
#print axioms JsProof.Test262.Uint8Encode.Effects.probes
#print axioms JsProof.Test262.Uint8Encode.Program
#print axioms JsProof.Test262.Uint8Encode.Program.probes
#print axioms JsProof.Test262.Uint8Encode.Guarded
#print axioms JsProof.Test262.Uint8Encode.guarded
#print axioms JsProof.Test262.Uint8Encode.guarded_iff
#print axioms JsProof.Test262.Uint8Encode.Executed
#print axioms JsProof.Test262.Uint8Encode.executed_iff
#print axioms JsProof.Test262.Uint8Encode.Executed.each
#print axioms JsProof.Test262.Uint8Encode.Runs
#print axioms JsProof.Test262.Uint8Encode.approved
#print axioms JsProof.Test262.Uint8Encode.approved_iff
#print axioms JsProof.Test262.Uint8Encode.Runs.mutation
#print axioms JsProof.Test262.Uint8Encode.Read.field
#print axioms JsProof.Test262.Uint8Encode.Read.object
#print axioms JsProof.Test262.Uint8Encode.Read.inline
#print axioms JsProof.Test262.Uint8Encode.Read.trailing
#print axioms JsProof.Test262.Uint8Encode.Read.before
#print axioms JsProof.Test262.Uint8Encode.Read.after
#print axioms JsProof.Test262.Uint8Encode.Read.fail
#print axioms JsProof.Test262.Uint8Encode.Read.close
#print axioms JsProof.Test262.Uint8Encode.Read.regular
#print axioms JsProof.Test262.Uint8Encode.Read.rows
#print axioms JsProof.Test262.Uint8Encode.Read.label
#print axioms JsProof.Test262.Uint8Encode.Read.throwing
#print axioms JsProof.Test262.Uint8Encode.Read.accessor
#print axioms JsProof.Test262.Uint8Encode.Read.measured
#print axioms JsProof.Test262.Uint8Encode.Read.invalid
#print axioms JsProof.Test262.Uint8Encode.Read.counted
#print axioms JsProof.Test262.Uint8Encode.Read.index
#print axioms JsProof.Test262.Uint8Encode.Read.update
#print axioms JsProof.Test262.Uint8Encode.Read.effects
#print axioms JsProof.Test262.Uint8Encode.lex
#print axioms JsProof.Test262.Uint8Encode.parse
#print axioms JsProof.Test262.Uint8Encode.Pass
#print axioms JsProof.Test262.Uint8Encode.verified
#print axioms JsProof.Test262.Uint8Encode.Pass.replay
#print axioms JsProof.Test262.Uint8Encode.Pass.observations
