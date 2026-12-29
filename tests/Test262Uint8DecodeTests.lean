import Test262Uint8Decode
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.Uint8Decode.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Uint8Text
open BufferSlots.Read (ascii)
def read (src : String) : Option Program := (lex src).toOption.bind parse
def result (src : String) (useArray : Bool := true) := (read src).map (approved useArray)

example : result "assert.compareArray(Uint8Array.fromBase64(\"AQ==\"),[1]);assert.throws(SyntaxError,function(){Uint8Array.fromBase64(\"AR==\",{ lastChunkHandling:\"strict\"});});" true = some true := by kernel_rfl
example : result "var target=new Uint8Array([8,9]);var result=target.setFromBase64(\"AQ==\");assert.sameValue(result.read,4);assert.sameValue(result.written,1);assert.compareArray(target,[1,9]);" true = some true := by kernel_rfl
example : result "assert.throws(SyntaxError,function(){var target=new Uint8Array([9]);target.setFromBase64(\"*\");});" false = some true := by kernel_rfl
example : result "var standardBase64Vectors=[[\"AQ==\",[1]],];standardBase64Vectors.forEach(function(pair){var arr=Uint8Array.fromBase64(pair[0]);assert.sameValue(Object.getPrototypeOf(arr),Uint8Array.prototype,\"decoding \"+pair[0]);assert.sameValue(arr.length,pair[1].length,\"decoding \"+pair[0]);assert.sameValue(arr.buffer.byteLength,pair[1].length,\"decoding \"+pair[0]);assert.compareArray(arr,pair[1],\"decoding \"+pair[0]);});" true = some true := by kernel_rfl
example : result "var standardBase64Vectors=[[\"AQ==\",[1]],];standardBase64Vectors.forEach(function(pair){var allFF=[9,8];var target=new Uint8Array(allFF);var result=target.setFromBase64(pair[0]);assert.sameValue(result.read,pair[0].length);assert.sameValue(result.written,pair[1].length);var expected=pair[1].concat(allFF.slice(pair[1].length))\nassert.compareArray(target,expected,\"decoding \"+pair[0]);});" true = some true := by kernel_rfl
example : result "var whitespaceKinds=[[\"A\\x0DQ==\",\"cr\"]];whitespaceKinds.forEach(function(pair){var arr=Uint8Array.fromBase64(pair[0]);assert.sameValue(arr.length,1);assert.sameValue(arr.buffer.byteLength,1);assert.compareArray(arr,[1],\"ascii whitespace: \"+pair[1]);});" true = some true := by kernel_rfl
example : result "var whitespaceKinds=[[\"A\\x0CQ==\",\"ff\"]];whitespaceKinds.forEach(function(pair){var target=new Uint8Array([8,9]);var result=target.setFromBase64(pair[0]);assert.sameValue(result.read,5);assert.sameValue(result.written,1);assert.compareArray(target,[1,9],\"ascii whitespace: \"+pair[1]);});" true = some true := by kernel_rfl
example : result "var illegal=[\"−−\",\"＋＋\",\"\\u2009\",\"BBBB=\"];illegal.forEach(function(value){assert.throws(SyntaxError,function(){Uint8Array.fromBase64(value)});});" false = some true := by kernel_rfl
example : result "var illegal=[\"*\",\"AA==A\"];illegal.forEach(function(value){assert.throws(SyntaxError,function(){var target=new Uint8Array([8]);target.setFromBase64(value);});});" false = some true := by kernel_rfl
example : result "var illegal=[\"!\",\"=\"];illegal.forEach(function(value){assert.throws(SyntaxError,function(){Uint8Array.fromBase64(value);});assert.throws(SyntaxError,function(){Uint8Array.fromBase64(value,{lastChunkHandling:\"stop-before-partial\"});});});" false = some true := by kernel_rfl
example : result "var base=new Uint8Array([9,8,7,6,5]);var subarray=base.subarray(1,4);var result=subarray.setFromBase64(\"AQID*\");assert.sameValue(result.read,4);assert.sameValue(result.written,3);assert.compareArray(subarray,[1,2,3]);assert.compareArray(base,[9,1,2,3,5]);" true = some true := by kernel_rfl
example : result "var target=new Uint8Array([9,8,7,6]);assert.throws(SyntaxError,function(){target.setFromBase64(\"AQID!\");},\"err\");assert.compareArray(target,[1,2,3,6],\"retained\");" true = some true := by kernel_rfl

#guard result "var target=new Uint8Array([9,8,7,6]);assert.throws(SyntaxError,function(){target.setFromBase64(\"AQID!\");},\"err\");assert.compareArray(target,[9,8,7,6],\"retained\");" == some false
#guard result "var base=new Uint8Array([9,8,7,6,5]);var subarray=base.subarray(1,4);var result=subarray.setFromBase64(\"AQID*\");assert.sameValue(result.read,4);assert.sameValue(result.written,3);assert.compareArray(subarray,[1,2,3]);assert.compareArray(base,[9,1,2,3,4]);" == some false
#guard result "var target=new Uint8Array([8,9]);var result=target.setFromBase64(\"AQ==\");assert.sameValue(result.read,3);assert.sameValue(result.written,1);assert.compareArray(target,[1,9]);" == some false
#guard result "assert.compareArray(Uint8Array.fromBase64(\"AQ==\"),[1]);assert.throws(SyntaxError,function(){Uint8Array.fromBase64(\"AR==\",{ lastChunkHandling:\"loose\"});});" == some false
#guard result "var whitespaceKinds=[[\"A\\x0CQ==\",\"ff\"]];whitespaceKinds.forEach(function(pair){var target=new Uint8Array([8,9]);var result=target.setFromBase64(pair[0]);assert.sameValue(result.read,4);assert.sameValue(result.written,1);assert.compareArray(target,[1,9],\"ascii whitespace: \"+pair[1]);});" == some false
#guard result "var standardBase64Vectors=[[\"AQ==\",[2]],];standardBase64Vectors.forEach(function(pair){var arr=Uint8Array.fromBase64(pair[0]);assert.sameValue(Object.getPrototypeOf(arr),Uint8Array.prototype,\"decoding \"+pair[0]);assert.sameValue(arr.length,pair[1].length,\"decoding \"+pair[0]);assert.sameValue(arr.buffer.byteLength,pair[1].length,\"decoding \"+pair[0]);assert.compareArray(arr,pair[1],\"decoding \"+pair[0]);});" == some false
#guard result "var standardBase64Vectors=[[\"Ag==\",[1]],];standardBase64Vectors.forEach(function(pair){var allFF=[9,8];var target=new Uint8Array(allFF);var result=target.setFromBase64(pair[0]);assert.sameValue(result.read,pair[0].length);assert.sameValue(result.written,pair[1].length);var expected=pair[1].concat(allFF.slice(pair[1].length))\nassert.compareArray(target,expected,\"decoding \"+pair[0]);});" == some false
#guard read "target=new Uint8Array([9,8,7,6]);assert.throws(SyntaxError,function(){target.setFromBase64(\"AQID!\");},\"err\");assert.compareArray(target,[1,2,3,6],\"retained\");" == none
#guard read "var base=new Uint8Array([9,8,7,6,5]);var subarray=base.subarray(1,6);var result=subarray.setFromBase64(\"AQID*\");assert.sameValue(result.read,4);assert.sameValue(result.written,3);assert.compareArray(subarray,[1,2,3]);assert.compareArray(base,[9,1,2,3,5]);" == none
#guard read "var target=new Uint8Array([8,9]);var result=target.setFromBase64(\"AQ==\");assert.sameValue(result.n,4);assert.sameValue(result.written,1);assert.compareArray(target,[1,9]);" == none
#guard read "assert.compareArray(Uint8Array.fromBase64(\"AQ==\"),[1]);assert.throws(SyntaxError,function(){Uint8Array.fromBase64(\"AR==\",{ lastChunkHandling:\"strict\"});}); x;" == none
#guard read "var whitespaceKinds=[[\"A\\x0CQ==\",\"ff\"]];whitespaceKinds.forEach(function(pair){var target=new Uint8Array([8,9]);var result=target.setFromBase64(pair[1]);assert.sameValue(result.read,5);assert.sameValue(result.written,1);assert.compareArray(target,[1,9],\"ascii whitespace: \"+pair[1]);});" == none
#guard read "var illegal=[\"−−\",\"＋＋\",\"\\u2009\",\"BBBB=\"];illegal.forEach(function(input){assert.throws(SyntaxError,function(){Uint8Array.fromBase64(value)});});" == none
#guard read "var illegal=[\"*\",\"AA==A\"];illegal.forEach(function(value){assert.throws(SyntaxError,function(){let target=new Uint8Array([8]);target.setFromBase64(value);});});" == none
#guard read "var illegal=[];illegal.forEach(function(value){assert.throws(SyntaxError,function(){Uint8Array.fromBase64(value);});assert.throws(SyntaxError,function(){Uint8Array.fromBase64(value,{lastChunkHandling:\"stop-before-partial\"});});});" == none
#guard read "var standardBase64Vectors=[[\"AQ==\",[1]],];standardBase64Vectors.forEach(function(pair){var allFF=[9,8];var target=new Uint8Array(allFF);var result=target.setFromBase64(pair[0]);assert.sameValue(result.read,pair[0].length);assert.sameValue(result.written,pair[1].length);var expected=pair[1].concat(allFF.slice(pair[1].length)) assert.compareArray(target,expected,\"decoding \"+pair[0]);});" == none
#guard read "var whitespaceKinds=[[\"A\\x0DQ==\",\"cr\"]];whitespaceKinds.forEach(function(pair){var arr=Uint8Array.fromBase64(pair[0]);assert.sameValue(arr.length,1);assert.sameValue(arr.buffer.byteLength,7);assert.compareArray(arr,[1],\"ascii whitespace: \"+pair[1]);});" == none

example : Base64.decode false .loose (ascii "") 0 = ⟨0,[],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "!") 0 = ⟨0,[],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "!") 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii " ") 1 = ⟨1,[],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AA") 1 = ⟨2,[0],false⟩ := by kernel_rfl
example : Base64.decode false .stop (ascii "AA") 1 = ⟨0,[],false⟩ := by kernel_rfl
example : Base64.decode false .strict (ascii "AA") 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .stop (ascii "AA=") 1 = ⟨0,[],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AA=") 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AA==") 1 = ⟨4,[0],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AA== ") 1 = ⟨5,[0],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AA==!") 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AA!") 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AAA!") 1 = ⟨0,[],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AAA!") 2 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AAAB!") 2 = ⟨0,[],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AAAB!") 3 = ⟨4,[0,0,1],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AAAB!") 4 = ⟨4,[0,0,1],true⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AAABAA!") 4 = ⟨4,[0,0,1],true⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AAAB ") 3 = ⟨4,[0,0,1],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AAAB ") 4 = ⟨5,[0,0,1],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "A A A B") 3 = ⟨7,[0,0,1],false⟩ := by kernel_rfl
example : Base64.decode false .stop (ascii "AA AB AA =") 5 = ⟨5,[0,0,1],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AR==") 1 = ⟨4,[1],false⟩ := by kernel_rfl
example : Base64.decode false .strict (ascii "AR==") 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .stop (ascii "AR==") 1 = ⟨4,[1],false⟩ := by kernel_rfl
example : Base64.decode false .strict (ascii "AAB=") 2 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AAB=") 2 = ⟨4,[0,0],false⟩ := by kernel_rfl
example : Base64.decode true .strict (ascii "-_8A") 3 = ⟨4,[251,255,0],false⟩ := by kernel_rfl
example : Base64.decode true .strict (ascii "+/8A") 3 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "-_8A") 3 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AQI") 2 = ⟨3,[1,2],false⟩ := by kernel_rfl
example : Base64.decode false .strict (ascii "A Q I = ") 2 = ⟨8,[1,2],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AQID!") 3 = ⟨4,[1,2,3],false⟩ := by kernel_rfl
example : Base64.decode false .loose (ascii "AQID!") 4 = ⟨4,[1,2,3],true⟩ := by kernel_rfl
example : Base64.decode false .loose [65,9,81,61,61] 1 = ⟨5,[1],false⟩ := by kernel_rfl
example : Base64.decode false .loose [65,10,81,61,61] 1 = ⟨5,[1],false⟩ := by kernel_rfl
example : Base64.decode false .loose [65,12,81,61,61] 1 = ⟨5,[1],false⟩ := by kernel_rfl
example : Base64.decode false .loose [65,13,81,61,61] 1 = ⟨5,[1],false⟩ := by kernel_rfl
example : Base64.decode false .loose [65,32,81,61,61] 1 = ⟨5,[1],false⟩ := by kernel_rfl
example : Base64.decode false .loose [65,11,81,61,61] 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose [65,160,81,61,61] 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose [65,8232,81,61,61] 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose [65,8201,81,61,61] 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose [65,55296,81,61,61] 1 = ⟨0,[],true⟩ := by kernel_rfl
example : Base64.decode false .loose [65,65291,81,61,61] 1 = ⟨0,[],true⟩ := by kernel_rfl

end JsProof.Test262.Uint8Decode.Tests

#print axioms JsProof.Objects.Uint8Text.Base64.Tail
#print axioms JsProof.Objects.Uint8Text.Base64.Pending
#print axioms JsProof.Objects.Uint8Text.Base64.Step
#print axioms JsProof.Objects.Uint8Text.Base64.space
#print axioms JsProof.Objects.Uint8Text.Base64.padding
#print axioms JsProof.Objects.Uint8Text.Base64.accept
#print axioms JsProof.Objects.Uint8Text.Base64.advance
#print axioms JsProof.Objects.Uint8Text.Base64.halt
#print axioms JsProof.Objects.Uint8Text.Base64.finish
#print axioms JsProof.Objects.Uint8Text.Base64.commit
#print axioms JsProof.Objects.Uint8Text.Base64.scan
#print axioms JsProof.Objects.Uint8Text.Base64.decode
#print axioms JsProof.Objects.Uint8Text.Base64.no_capacity
#print axioms JsProof.Objects.Uint8Text.Base64.stop_invalid_digit
#print axioms JsProof.Objects.Uint8Text.Base64.limit_two
#print axioms JsProof.Objects.Uint8Text.Base64.limit_three
#print axioms JsProof.Objects.Uint8Text.Base64.Pending.Valid
#print axioms JsProof.Objects.Uint8Text.Base64.Step.Valid
#print axioms JsProof.Objects.Uint8Text.Base64.pad_valid
#print axioms JsProof.Objects.Uint8Text.Base64.accept_valid
#print axioms JsProof.Objects.Uint8Text.Base64.advance_valid
#print axioms JsProof.Objects.Uint8Text.Base64.halt_bound
#print axioms JsProof.Objects.Uint8Text.Base64.one_bound
#print axioms JsProof.Objects.Uint8Text.Base64.two_bound
#print axioms JsProof.Objects.Uint8Text.Base64.finish_bound
#print axioms JsProof.Objects.Uint8Text.Base64.commit_bound
#print axioms JsProof.Objects.Uint8Text.Base64.Runs
#print axioms JsProof.Objects.Uint8Text.Base64.scan_runs
#print axioms JsProof.Objects.Uint8Text.Base64.Runs.exact
#print axioms JsProof.Objects.Uint8Text.Base64.scan_iff
#print axioms JsProof.Objects.Uint8Text.Base64.Runs.deterministic
#print axioms JsProof.Objects.Uint8Text.Base64.current_valid
#print axioms JsProof.Objects.Uint8Text.Base64.Runs.bounds
#print axioms JsProof.Objects.Uint8Text.Base64.Decodes
#print axioms JsProof.Objects.Uint8Text.Base64.decode_iff
#print axioms JsProof.Objects.Uint8Text.Base64.Decodes.bounds
#print axioms JsProof.Objects.Uint8Text.Base64.decode_bound
#print axioms JsProof.Objects.Uint8Text.Base64.ordinary
#print axioms JsProof.Objects.Uint8Text.Base64.digit_step
#print axioms JsProof.Objects.Uint8Text.Base64.third_step
#print axioms JsProof.Objects.Uint8Text.Base64.fourth_step
#print axioms JsProof.Objects.Uint8Text.Base64.two_steps
#print axioms JsProof.Objects.Uint8Text.Base64.full_steps
#print axioms JsProof.Objects.Uint8Text.Base64.padded_steps2
#print axioms JsProof.Objects.Uint8Text.Base64.padded_steps3
#print axioms JsProof.Objects.Uint8Text.Base64.Encodes.decodes
#print axioms JsProof.Objects.Uint8Text.Base64.roundtrip
#print axioms JsProof.Objects.Uint8Text.Base64.Whole
#print axioms JsProof.Objects.Uint8Text.Base64.prepend
#print axioms JsProof.Objects.Uint8Text.Base64.Whole.behavior
#print axioms JsProof.Objects.Uint8Text.Base64.Whole.at_limit
#print axioms JsProof.Objects.Uint8Text.Base64.Whole.bad_suffix
#print axioms JsProof.Objects.Uint8Text.Base64.equal_then_invalid
#print axioms JsProof.Objects.Uint8Text.Base64.partial_drop
#print axioms JsProof.Objects.Uint8Text.Base64.partial_strict
#print axioms JsProof.Objects.Uint8Text.Base64.strict_bits2
#print axioms JsProof.Objects.Uint8Text.Base64.strict_bits3
#print axioms JsProof.Test262.Uint8Decode.Request
#print axioms JsProof.Test262.Uint8Decode.Request.method
#print axioms JsProof.Test262.Uint8Decode.Request.window
#print axioms JsProof.Test262.Uint8Decode.Request.data
#print axioms JsProof.Test262.Uint8Decode.Request.env
#print axioms JsProof.Test262.Uint8Decode.Request.view
#print axioms JsProof.Test262.Uint8Decode.Request.receiver
#print axioms JsProof.Test262.Uint8Decode.Request.initial
#print axioms JsProof.Test262.Uint8Decode.Request.read
#print axioms JsProof.Test262.Uint8Decode.Checked
#print axioms JsProof.Test262.Uint8Decode.read_iff
#print axioms JsProof.Test262.Uint8Decode.setup
#print axioms JsProof.Test262.Uint8Decode.Accepted
#print axioms JsProof.Test262.Uint8Decode.setup_iff
#print axioms JsProof.Test262.Uint8Decode.mode
#print axioms JsProof.Test262.Uint8Decode.cap
#print axioms JsProof.Test262.Uint8Decode.decoded
#print axioms JsProof.Test262.Uint8Decode.DecodedAs
#print axioms JsProof.Test262.Uint8Decode.decoded_iff
#print axioms JsProof.Test262.Uint8Decode.DecodedAs.bounded
#print axioms JsProof.Test262.Uint8Decode.Program
#print axioms JsProof.Test262.Uint8Decode.deliver
#print axioms JsProof.Test262.Uint8Decode.Delivered
#print axioms JsProof.Test262.Uint8Decode.deliver_iff
#print axioms JsProof.Test262.Uint8Decode.run
#print axioms JsProof.Test262.Uint8Decode.Called
#print axioms JsProof.Test262.Uint8Decode.call_iff
#print axioms JsProof.Test262.Uint8Decode.Called.unique
#print axioms JsProof.Test262.Uint8Decode.Called.abrupt
#print axioms JsProof.Test262.Uint8Decode.Called.success
#print axioms JsProof.Test262.Uint8Decode.Called.new_array
#print axioms JsProof.Test262.Uint8Decode.approved
#print axioms JsProof.Test262.Uint8Decode.Runs
#print axioms JsProof.Test262.Uint8Decode.approved_iff
#print axioms JsProof.Test262.Uint8Decode.Read.fromCall
#print axioms JsProof.Test262.Uint8Decode.Read.setCall
#print axioms JsProof.Test262.Uint8Decode.Read.input
#print axioms JsProof.Test262.Uint8Decode.Read.factoryCase
#print axioms JsProof.Test262.Uint8Decode.Read.reject
#print axioms JsProof.Test262.Uint8Decode.Read.setRead
#print axioms JsProof.Test262.Uint8Decode.Read.destination
#print axioms JsProof.Test262.Uint8Decode.Read.subarray
#print axioms JsProof.Test262.Uint8Decode.Read.snapshot
#print axioms JsProof.Test262.Uint8Decode.Read.snapshots
#print axioms JsProof.Test262.Uint8Decode.Read.factory
#print axioms JsProof.Test262.Uint8Decode.Read.into
#print axioms JsProof.Test262.Uint8Decode.Read.table
#print axioms JsProof.Test262.Uint8Decode.Read.labeled
#print axioms JsProof.Test262.Uint8Decode.Read.whitespaceCase
#print axioms JsProof.Test262.Uint8Decode.Read.whitespaceCreate
#print axioms JsProof.Test262.Uint8Decode.Read.whitespace
#print axioms JsProof.Test262.Uint8Decode.Read.Callback
#print axioms JsProof.Test262.Uint8Decode.Read.illegalCase
#print axioms JsProof.Test262.Uint8Decode.Read.illegalBody
#print axioms JsProof.Test262.Uint8Decode.Read.illegal
#print axioms JsProof.Test262.Uint8Decode.Read.direct
#print axioms JsProof.Test262.Uint8Decode.Read.rows
#print axioms JsProof.Test262.Uint8Decode.Read.entire
#print axioms JsProof.Test262.Uint8Decode.parse
#print axioms JsProof.Test262.Uint8Decode.lex
#print axioms JsProof.Test262.Uint8Decode.Pass
#print axioms JsProof.Test262.Uint8Decode.verified
#print axioms JsProof.Test262.Uint8Decode.Pass.replay
#print axioms JsProof.Test262.Uint8Decode.Pass.probes
#print axioms JsProof.Test262.Uint8Decode.success_bytes
#print axioms JsProof.Test262.Uint8Decode.fresh_layout
