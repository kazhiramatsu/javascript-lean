import Test262Uint8Hex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.Uint8Hex.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store

def accepts (array : Bool) (body : String) : Bool :=
  match lex body with
  | .ok tokens => match parse tokens with
    | some p => approved array p
    | none => false
  | _ => false

def arrays := "var cases=[[\"A0Fe\",[160,254]],[\"11\",[17]],];cases.forEach(function(pair){var arr=Uint8Array.fromHex(pair[0]);assert.sameValue(Object.getPrototypeOf(arr),Uint8Array.prototype,\"decoding \"+pair[0]);assert.sameValue(arr.length,pair[1].length,\"decoding \"+pair[0]);assert.sameValue(arr.buffer.byteLength,pair[1].length,\"decoding \"+pair[0]);assert.compareArray(arr,pair[1],\"decoding \"+pair[0]);});"
def into := "var cases=[[\"00FF\",[0,255]]];cases.forEach(function(pair){var allFF=[5,6,7];var target=new Uint8Array(allFF);var result=target.setFromHex(pair[0]);assert.sameValue(result.read,pair[0].length);assert.sameValue(result.written,pair[1].length);var expected=pair[1].concat(allFF.slice(pair[1].length))\nassert.compareArray(target,expected,\"decoding \"+pair[0]);});"
def invalid := "var illegal=[\"qz\",'\\x0B8'];illegal.forEach(function(value){assert.throws(SyntaxError,function(){Uint8Array.fromHex(value)});});"
def invalidInto := "var illegal=['x!',\"\\uD800a\"];illegal.forEach(function(value){assert.throws(SyntaxError,function(){var target=new Uint8Array([0]);target.setFromHex(value);});});"
def badPrefix := "var illegal=['5fk0'];illegal.forEach(function(value){var target=new Uint8Array([0,7]);assert.throws(SyntaxError,function(){target.setFromHex(value);});assert.compareArray(target,[95,7],\"decoding from \"+value);});var target=new Uint8Array([2]);assert.throws(SyntaxError,function(){target.setFromHex('008')});assert.compareArray(target,[2],\"when length is odd no data is written\");"
def explicit := "var target=new Uint8Array([4]);var result=target.setFromHex('aEzz');assert.sameValue(result.read,2);assert.sameValue(result.written,1);assert.compareArray(target,[174]);"
def alias := "var base=new Uint8Array([9,8,7]);var subarray=base.subarray(1,2);var result=subarray.setFromHex('00ff');assert.sameValue(result.read,2);assert.sameValue(result.written,1);assert.compareArray(subarray,[0]);assert.compareArray(base,[9,0,7]);"
def short := "var zeroLength=new Uint8Array(0);assert.throws(SyntaxError,function(){zeroLength.setFromHex('fff')},\"Uint8Array has length 0\");var nonZeroLength=new Uint8Array(4);assert.throws(SyntaxError,function(){nonZeroLength.setFromHex('0ab')},\"Uint8Array has length >0\");"
def single := "assert.throws(SyntaxError,function(){Uint8Array.fromHex('abc');});"
def encoded := "assert.sameValue((new Uint8Array([0,9,172,240])).toHex(),\"0009acf0\");"


example : Hex.decode [65,70,97,98] 4 = ⟨4,[175,171],false⟩ := by kernel_rfl
example : Hex.decode [48] 0 = Hex.fail := by kernel_rfl
example : Hex.decode [49,48,102] 1 = Hex.fail := by kernel_rfl
example : Hex.decode [49,48,120,70] 1 = ⟨2,[16],false⟩ := by kernel_rfl
example : Hex.decode [49,48,120,70] 2 = ⟨2,[16],true⟩ := by kernel_rfl
example : Hex.decode [49,48,0xd800,0xdc01] 2 = ⟨2,[16],true⟩ := by kernel_rfl
example : Hex.encode [1,15,16,255] = [48,49,48,102,49,48,102,102] := by kernel_rfl
example : run (.toHex (.full [256])) = none := by kernel_rfl
example : run (.fromHex [45,49]) = some (.syntax none) := by kernel_rfl

theorem subarray_error :
    Called (.setFromHex ⟨[7],[5,6],[9]⟩ [70,48,32,48])
      (.syntax (some ⟨[7],[240,6],[9]⟩)) := call_iff.mp (by kernel_rfl)

theorem subarray_filled :
    Called (.setFromHex ⟨[7],[5],[9]⟩ [70,48,32,48])
      (.stored ⟨[7],[240],[9]⟩ ⟨2,1⟩) := call_iff.mp (by kernel_rfl)

theorem no_copy_if_odd :
    Called (.setFromHex (.full [1,2,3]) [51,55,57])
      (.syntax (some (.full [1,2,3]))) := odd_writes_nothing
        (ready_iff.mp (by kernel_rfl)) (by decide) (by decide)

theorem source_replayed : accepts false single = true := by kernel_rfl
theorem invalid_replayed : accepts false invalid = true := by kernel_rfl
theorem encode_replayed : accepts false encoded = true := by kernel_rfl
theorem write_replayed : accepts true explicit = true := by kernel_rfl

#guard accepts true arrays
#guard accepts true into
#guard accepts true alias
#guard accepts true badPrefix
#guard accepts false short
#guard accepts false invalidInto
#guard accepts true (explicit ++ explicit)
#guard !accepts true ""
#guard !accepts false arrays
#guard !accepts true encoded
#guard !accepts false (single.replace "abc" "ab")
#guard !accepts false (single.replace "SyntaxError" "TypeError")
#guard !accepts false (single ++ "skip()")
#guard !accepts false (encoded.replace "acf0" "ACF0")
#guard !accepts false (encoded.replace "172" "256")
#guard !accepts false (encoded.replace "0,9" "0,,9")
#guard !accepts false (invalid.replace "qz" "22")
#guard !accepts false (invalid.replace "value)" "v)")
#guard !accepts false (short.replace "fff" "ff")
#guard !accepts false (invalidInto.replace "D800" "0030")
#guard !accepts true (into.replace "\n" " ")
#guard !accepts true (into.replace "var expected" "var cases")
#guard !accepts true (arrays.replace "160" "161")
#guard !accepts true (arrays.replace "pair[0]" "pair[1]")
#guard !accepts true (arrays.replace "arr.buffer" "arr")
#guard !accepts true (alias.replace "1,2" "1,4")
#guard !accepts true (alias.replace "9,0,7" "9,8,7")
#guard !accepts true (badPrefix.replace "95,7" "0,7")
#guard !accepts true (badPrefix.replace "target,[2]" "target,[0]")
#guard !accepts true (explicit.replace "read,2" "read,4")
#guard !accepts true (explicit.replace "written,1" "written,2")
#guard !accepts true (explicit.replace "aEzz" "aEz")


end JsProof.Test262.Uint8Hex.Tests

#print axioms JsProof.Objects.Uint8Text.Decoded
#print axioms JsProof.Objects.Uint8Text.Octets
#print axioms JsProof.Objects.Uint8Text.Decoded.written
#print axioms JsProof.Objects.Uint8Text.Bounded
#print axioms JsProof.Objects.Uint8Text.Report
#print axioms JsProof.Objects.Uint8Text.Decoded.answer
#print axioms JsProof.Objects.Uint8Text.Decoded.error_iff
#print axioms JsProof.Objects.Uint8Text.Decoded.normal_iff
#print axioms JsProof.Objects.Uint8Text.octets_cons
#print axioms JsProof.Objects.Uint8Text.octets_append
#print axioms JsProof.Objects.Uint8Text.octets_iff
#print axioms JsProof.Objects.Uint8Text.Hex.empty
#print axioms JsProof.Objects.Uint8Text.Hex.fail
#print axioms JsProof.Objects.Uint8Text.Hex.emit
#print axioms JsProof.Objects.Uint8Text.Hex.scan
#print axioms JsProof.Objects.Uint8Text.Hex.decode
#print axioms JsProof.Objects.Uint8Text.Hex.Scan
#print axioms JsProof.Objects.Uint8Text.Hex.Decodes
#print axioms JsProof.Objects.Uint8Text.Hex.scan_run
#print axioms JsProof.Objects.Uint8Text.Hex.Scan.run
#print axioms JsProof.Objects.Uint8Text.Hex.decode_iff
#print axioms JsProof.Objects.Uint8Text.Hex.Decodes.unique
#print axioms JsProof.Objects.Uint8Text.Hex.nibble
#print axioms JsProof.Objects.Uint8Text.Hex.hex_value
#print axioms JsProof.Objects.Uint8Text.Hex.Scan.bounds
#print axioms JsProof.Objects.Uint8Text.Hex.Decodes.bounds
#print axioms JsProof.Objects.Uint8Text.Hex.odd_length
#print axioms JsProof.Objects.Uint8Text.Hex.encode
#print axioms JsProof.Objects.Uint8Text.Hex.encoded_length
#print axioms JsProof.Objects.Uint8Text.Hex.joined
#print axioms JsProof.Objects.Uint8Text.Hex.emit_joined
#print axioms JsProof.Objects.Uint8Text.Hex.scan_prefix
#print axioms JsProof.Objects.Uint8Text.Hex.prefix_parity
#print axioms JsProof.Objects.Uint8Text.Hex.invalid_after
#print axioms JsProof.Objects.Uint8Text.Hex.capacity_stop
#print axioms JsProof.Objects.Uint8Text.Hex.roundtrip
#print axioms JsProof.Test262.Uint8Store.Points
#print axioms JsProof.Test262.Uint8Store.paint_total
#print axioms JsProof.Test262.Uint8Store.first_read
#print axioms JsProof.Test262.Uint8Store.painted
#print axioms JsProof.Test262.Uint8Store.Points.preserve
#print axioms JsProof.Test262.Uint8Store.Points.replace
#print axioms JsProof.Test262.Uint8Store.Points.writeWindow
#print axioms JsProof.Test262.Uint8Store.not_touched
#print axioms JsProof.Test262.Uint8Store.Target
#print axioms JsProof.Test262.Uint8Store.Target.full
#print axioms JsProof.Test262.Uint8Store.Target.bytes
#print axioms JsProof.Test262.Uint8Store.Target.put
#print axioms JsProof.Test262.Uint8Store.Target.window
#print axioms JsProof.Test262.Uint8Store.Target.record
#print axioms JsProof.Test262.Uint8Store.Ready
#print axioms JsProof.Test262.Uint8Store.ready
#print axioms JsProof.Test262.Uint8Store.ready_iff
#print axioms JsProof.Test262.Uint8Store.Target.fits
#print axioms JsProof.Test262.Uint8Store.Target.live
#print axioms JsProof.Test262.Uint8Store.Ready.allocated
#print axioms JsProof.Test262.Uint8Store.Target.kept
#print axioms JsProof.Test262.Uint8Store.readKey
#print axioms JsProof.Test262.Uint8Store.writtenKey
#print axioms JsProof.Test262.Uint8Store.reportObject
#print axioms JsProof.Test262.Uint8Store.reported
#print axioms JsProof.Test262.Uint8Store.Copied
#print axioms JsProof.Test262.Uint8Store.copy
#print axioms JsProof.Test262.Uint8Store.no_writes
#print axioms JsProof.Test262.Uint8Store.Output
#print axioms JsProof.Test262.Uint8Store.create
#print axioms JsProof.Test262.Uint8Store.commit
#print axioms JsProof.Test262.Uint8Store.Viewed
#print axioms JsProof.Test262.Uint8Store.Ready.viewed
#print axioms JsProof.Test262.Uint8Store.Created
#print axioms JsProof.Test262.Uint8Store.create_iff
#print axioms JsProof.Test262.Uint8Store.Returns
#print axioms JsProof.Test262.Uint8Store.Committed
#print axioms JsProof.Test262.Uint8Store.commit_iff
#print axioms JsProof.Test262.Uint8Store.Committed.abrupt
#print axioms JsProof.Test262.Uint8Store.Committed.normal
#print axioms JsProof.Test262.Uint8Store.Claim
#print axioms JsProof.Test262.Uint8Store.Claim.helper
#print axioms JsProof.Test262.Uint8Store.Claim.assertions
#print axioms JsProof.Test262.Uint8Store.Claim.check
#print axioms JsProof.Test262.Uint8Store.Observed
#print axioms JsProof.Test262.Uint8Store.observed_iff
#print axioms JsProof.Test262.Uint8Store.Probe
#print axioms JsProof.Test262.Uint8Store.Suite
#print axioms JsProof.Test262.Uint8Store.helper
#print axioms JsProof.Test262.Uint8Store.nChecks
#print axioms JsProof.Test262.Uint8Store.passed
#print axioms JsProof.Test262.Uint8Store.Executed
#print axioms JsProof.Test262.Uint8Store.passed_iff
#print axioms JsProof.Test262.Uint8Store.Executed.each
#print axioms JsProof.Test262.Uint8Store.Read.Parts
#print axioms JsProof.Test262.Uint8Store.Read.Parser
#print axioms JsProof.Test262.Uint8Store.Read.take
#print axioms JsProof.Test262.Uint8Store.Read.str
#print axioms JsProof.Test262.Uint8Store.Read.number
#print axioms JsProof.Test262.Uint8Store.Read.octet
#print axioms JsProof.Test262.Uint8Store.Read.text
#print axioms JsProof.Test262.Uint8Store.Read.elements
#print axioms JsProof.Test262.Uint8Store.Read.array
#print axioms JsProof.Test262.Uint8Store.Read.vector
#print axioms JsProof.Test262.Uint8Store.Read.pair
#print axioms JsProof.Test262.Uint8Store.Read.loop
#print axioms JsProof.Test262.Uint8Store.Read.close
#print axioms JsProof.Test262.Uint8Store.Read.throwsSyntax
#print axioms JsProof.Test262.Uint8Store.Read.allocate
#print axioms JsProof.Test262.Uint8Store.Read.bind
#print axioms JsProof.Test262.Uint8Store.Read.asserts
#print axioms JsProof.Test262.Uint8Store.Read.same
#print axioms JsProof.Test262.Uint8Store.Read.compare
#print axioms JsProof.Test262.Uint8Store.Read.newTarget
#print axioms JsProof.Test262.Uint8Store.Read.expected
#print axioms JsProof.Test262.Uint8Store.Read.count
#print axioms JsProof.Test262.Uint8Store.Read.counts
#print axioms JsProof.Test262.Uint8Store.Read.endStmt
#print axioms JsProof.Test262.Uint8Store.Read.many
#print axioms JsProof.Test262.Uint8Store.Read.finish
#print axioms JsProof.Test262.Uint8Store.Read.all
#print axioms JsProof.Test262.Uint8Hex.Request
#print axioms JsProof.Test262.Uint8Hex.Program
#print axioms JsProof.Test262.Uint8Hex.run
#print axioms JsProof.Test262.Uint8Hex.Called
#print axioms JsProof.Test262.Uint8Hex.call_iff
#print axioms JsProof.Test262.Uint8Hex.Called.unique
#print axioms JsProof.Test262.Uint8Hex.abrupt_state
#print axioms JsProof.Test262.Uint8Hex.odd_writes_nothing
#print axioms JsProof.Test262.Uint8Hex.approved
#print axioms JsProof.Test262.Uint8Hex.Runs
#print axioms JsProof.Test262.Uint8Hex.approved_iff
#print axioms JsProof.Test262.Uint8Hex.Read.first
#print axioms JsProof.Test262.Uint8Hex.Read.second
#print axioms JsProof.Test262.Uint8Hex.Read.len
#print axioms JsProof.Test262.Uint8Hex.Read.label
#print axioms JsProof.Test262.Uint8Hex.Read.fromCall
#print axioms JsProof.Test262.Uint8Hex.Read.setCall
#print axioms JsProof.Test262.Uint8Hex.Read.factory
#print axioms JsProof.Test262.Uint8Hex.Read.into
#print axioms JsProof.Test262.Uint8Hex.Read.table
#print axioms JsProof.Test262.Uint8Hex.Read.setRead
#print axioms JsProof.Test262.Uint8Hex.Read.target
#print axioms JsProof.Test262.Uint8Hex.Read.sectionView
#print axioms JsProof.Test262.Uint8Hex.Read.sectionView_exact
#print axioms JsProof.Test262.Uint8Hex.Read.subarray
#print axioms JsProof.Test262.Uint8Hex.Read.encode
#print axioms JsProof.Test262.Uint8Hex.Read.thrown
#print axioms JsProof.Test262.Uint8Hex.Read.oddFactory
#print axioms JsProof.Test262.Uint8Hex.Read.blank
#print axioms JsProof.Test262.Uint8Hex.Read.oddTargets
#print axioms JsProof.Test262.Uint8Hex.Read.rejectFactory
#print axioms JsProof.Test262.Uint8Hex.Read.rejectInto
#print axioms JsProof.Test262.Uint8Hex.Read.snapshot
#print axioms JsProof.Test262.Uint8Hex.Read.prefixFailure
#print axioms JsProof.Test262.Uint8Hex.Read.failures
#print axioms JsProof.Test262.Uint8Hex.lex
#print axioms JsProof.Test262.Uint8Hex.parse
#print axioms JsProof.Test262.Uint8Hex.Pass
#print axioms JsProof.Test262.Uint8Hex.verified
#print axioms JsProof.Test262.Uint8Hex.Pass.replay
#print axioms JsProof.Test262.Uint8Hex.Pass.probes
#print axioms JsProof.Test262.Uint8Hex.successful_counts
#print axioms JsProof.Test262.Uint8Hex.success_bytes
#print axioms JsProof.Test262.Uint8Hex.Tests.subarray_error
#print axioms JsProof.Test262.Uint8Hex.Tests.subarray_filled
#print axioms JsProof.Test262.Uint8Hex.Tests.no_copy_if_odd
#print axioms JsProof.Test262.Uint8Hex.Tests.source_replayed
#print axioms JsProof.Test262.Uint8Hex.Tests.invalid_replayed
#print axioms JsProof.Test262.Uint8Hex.Tests.encode_replayed
#print axioms JsProof.Test262.Uint8Hex.Tests.write_replayed
