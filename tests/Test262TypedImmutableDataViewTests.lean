import Test262TypedImmutableDataView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.TypedImmutableDataView.Tests

open JsProof.Values

def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : approved ⟨.int8,"getInt8","getInt8","getInt8"⟩ = false := by kernel_rfl
example : approved ⟨.uint8,"getUint8","getUint8","setUint8"⟩ = true := by kernel_rfl
example : approved ⟨.bigInt64,"getBigInt64","getBigUint64","setBigInt64"⟩ = false := by kernel_rfl
example : Writable .float32 := contrast _
example : Gate.Reason.error .immutable = .typeError := by kernel_rfl
example : blocked .uint16 (companionInput .uint16) = (.error .immutable,cleared .uint16) :=
  (denied _ _ (fun _ h => (.ok (.primitive .null),h))).1

example : inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[]);" = some true := by kernel_rfl
example : inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getBigUint64(byteOffset),(new DataView(new ArrayBuffer(8))).getBigUint64(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setBigUint64(byteOffset,value);});\nassert.compareArray(calls,[]);" = some true := by kernel_rfl
example : inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getFloat16(byteOffset),(new DataView(new ArrayBuffer(8))).getFloat16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setFloat16(byteOffset,value);});\nassert.compareArray(calls,[]);" = some true := by kernel_rfl
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return\n0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(9)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getUint16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setUint16(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.getInt16(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setFake(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setInt16(value,byteOffset);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\nassert.throws(TypeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(RangeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"2\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[1]);" == none
#guard inspect "var a=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[]);" == none
#guard inspect "var iab=(new ArrayBuffer(8)).transferToImmutable(); var view=new DataView(iab);\nvar calls=[]; var byteOffset={valueOf(){calls.push('byteOffset.valueOf');return 0;}};\nvar value={valueOf(){calls.push('value.valueOf');return \"1\";}};\nassert.sameValue(view.getInt16(byteOffset),(new DataView(new ArrayBuffer(8))).getInt16(byteOffset),'zero');\ncalls=[]; assert.throws(TypeError,function(){view.setInt16(byteOffset,value);});\nassert.compareArray(calls,[]); ignored();" == none


end JsProof.Test262.TypedImmutableDataView.Tests

#print axioms JsProof.Test262.TypedImmutableDataView.Gate.Protected
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.Reason
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.Reason.error
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.Result
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.lift
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.enter
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.Enters
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.enter_iff
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.Enters.unique
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.reader
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.refusal
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.immutable_iff
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.run
#print axioms JsProof.Test262.TypedImmutableDataView.Gate.no_write
#print axioms JsProof.Test262.TypedImmutableDataView.Site
#print axioms JsProof.Test262.TypedImmutableDataView.source
#print axioms JsProof.Test262.TypedImmutableDataView.Site.buffer
#print axioms JsProof.Test262.TypedImmutableDataView.Site.view
#print axioms JsProof.Test262.TypedImmutableDataView.Site.receiver
#print axioms JsProof.Test262.TypedImmutableDataView.Site.slot
#print axioms JsProof.Test262.TypedImmutableDataView.initial
#print axioms JsProof.Test262.TypedImmutableDataView.destination
#print axioms JsProof.Test262.TypedImmutableDataView.detached
#print axioms JsProof.Test262.TypedImmutableDataView.data
#print axioms JsProof.Test262.TypedImmutableDataView.buffers
#print axioms JsProof.Test262.TypedImmutableDataView.slots
#print axioms JsProof.Test262.TypedImmutableDataView.locked
#print axioms JsProof.Test262.TypedImmutableDataView.measure
#print axioms JsProof.Test262.TypedImmutableDataView.Site.reference
#print axioms JsProof.Test262.TypedImmutableDataView.Site.input
#print axioms JsProof.Test262.TypedImmutableDataView.Site.created
#print axioms JsProof.Test262.TypedImmutableDataView.Constructed
#print axioms JsProof.Test262.TypedImmutableDataView.constructed
#print axioms JsProof.Test262.TypedImmutableDataView.Prepared
#print axioms JsProof.Test262.TypedImmutableDataView.prepared
#print axioms JsProof.Test262.TypedImmutableDataView.address
#print axioms JsProof.Test262.TypedImmutableDataView.Memory
#print axioms JsProof.Test262.TypedImmutableDataView.offsetId
#print axioms JsProof.Test262.TypedImmutableDataView.offsetFn
#print axioms JsProof.Test262.TypedImmutableDataView.valueId
#print axioms JsProof.Test262.TypedImmutableDataView.valueFn
#print axioms JsProof.Test262.TypedImmutableDataView.getFn
#print axioms JsProof.Test262.TypedImmutableDataView.setFn
#print axioms JsProof.Test262.TypedImmutableDataView.empty
#print axioms JsProof.Test262.TypedImmutableDataView.methodKey
#print axioms JsProof.Test262.TypedImmutableDataView.prototype
#print axioms JsProof.Test262.TypedImmutableDataView.literal
#print axioms JsProof.Test262.TypedImmutableDataView.view
#print axioms JsProof.Test262.TypedImmutableDataView.realm
#print axioms JsProof.Test262.TypedImmutableDataView.reset
#print axioms JsProof.Test262.TypedImmutableDataView.reset_fresh
#print axioms JsProof.Test262.TypedImmutableDataView.label
#print axioms JsProof.Test262.TypedImmutableDataView.push
#print axioms JsProof.Test262.TypedImmutableDataView.offsetLabel
#print axioms JsProof.Test262.TypedImmutableDataView.valueLabel
#print axioms JsProof.Test262.TypedImmutableDataView.inert
#print axioms JsProof.Test262.TypedImmutableDataView.dispatch
#print axioms JsProof.Test262.TypedImmutableDataView.conversion
#print axioms JsProof.Test262.TypedImmutableDataView.ops
#print axioms JsProof.Test262.TypedImmutableDataView.offset
#print axioms JsProof.Test262.TypedImmutableDataView.stringOne
#print axioms JsProof.Test262.TypedImmutableDataView.Actual
#print axioms JsProof.Test262.TypedImmutableDataView.offset_iff
#print axioms JsProof.Test262.TypedImmutableDataView.zero_index
#print axioms JsProof.Test262.TypedImmutableDataView.record
#print axioms JsProof.Test262.TypedImmutableDataView.once
#print axioms JsProof.Test262.TypedImmutableDataView.twice
#print axioms JsProof.Test262.TypedImmutableDataView.pair
#print axioms JsProof.Test262.TypedImmutableDataView.afterFirst
#print axioms JsProof.Test262.TypedImmutableDataView.afterBoth
#print axioms JsProof.Test262.TypedImmutableDataView.cleared
#print axioms JsProof.Test262.TypedImmutableDataView.companion
#print axioms JsProof.Test262.TypedImmutableDataView.afterValue
#print axioms JsProof.Test262.TypedImmutableDataView.offset_first
#print axioms JsProof.Test262.TypedImmutableDataView.offset_second
#print axioms JsProof.Test262.TypedImmutableDataView.reset_offset
#print axioms JsProof.Test262.TypedImmutableDataView.Returned
#print axioms JsProof.Test262.TypedImmutableDataView.reset_value
#print axioms JsProof.Test262.TypedImmutableDataView.one_bigint
#print axioms JsProof.Test262.TypedImmutableDataView.one_number
#print axioms JsProof.Test262.TypedImmutableDataView.Reads
#print axioms JsProof.Test262.TypedImmutableDataView.Seen
#print axioms JsProof.Test262.TypedImmutableDataView.observed
#print axioms JsProof.Test262.TypedImmutableDataView.Empty
#print axioms JsProof.Test262.TypedImmutableDataView.replaced
#print axioms JsProof.Test262.TypedImmutableDataView.mutable_log
#print axioms JsProof.Test262.TypedImmutableDataView.one
#print axioms JsProof.Test262.TypedImmutableDataView.input
#print axioms JsProof.Test262.TypedImmutableDataView.access
#print axioms JsProof.Test262.TypedImmutableDataView.slot_at
#print axioms JsProof.Test262.TypedImmutableDataView.Reading
#print axioms JsProof.Test262.TypedImmutableDataView.ready
#print axioms JsProof.Test262.TypedImmutableDataView.reading_iff
#print axioms JsProof.Test262.TypedImmutableDataView.lhs
#print axioms JsProof.Test262.TypedImmutableDataView.rhs
#print axioms JsProof.Test262.TypedImmutableDataView.same
#print axioms JsProof.Test262.TypedImmutableDataView.After
#print axioms JsProof.Test262.TypedImmutableDataView.select
#print axioms JsProof.Test262.TypedImmutableDataView.setter
#print axioms JsProof.Test262.TypedImmutableDataView.blocked
#print axioms JsProof.Test262.TypedImmutableDataView.denied
#print axioms JsProof.Test262.TypedImmutableDataView.constructorKey
#print axioms JsProof.Test262.TypedImmutableDataView.errorPrototype
#print axioms JsProof.Test262.TypedImmutableDataView.errorRealm
#print axioms JsProof.Test262.TypedImmutableDataView.raised
#print axioms JsProof.Test262.TypedImmutableDataView.Caught
#print axioms JsProof.Test262.TypedImmutableDataView.caught
#print axioms JsProof.Test262.TypedImmutableDataView.allowed
#print axioms JsProof.Test262.TypedImmutableDataView.companionInput
#print axioms JsProof.Test262.TypedImmutableDataView.writable
#print axioms JsProof.Test262.TypedImmutableDataView.Writable
#print axioms JsProof.Test262.TypedImmutableDataView.contrast
#print axioms JsProof.Test262.TypedImmutableDataView.lex
#print axioms JsProof.Test262.TypedImmutableDataView.Program
#print axioms JsProof.Test262.TypedImmutableDataView.approved
#print axioms JsProof.Test262.TypedImmutableDataView.hooks
#print axioms JsProof.Test262.TypedImmutableDataView.parse
#print axioms JsProof.Test262.TypedImmutableDataView.Runs
#print axioms JsProof.Test262.TypedImmutableDataView.approved_iff
#print axioms JsProof.Test262.TypedImmutableDataView.Pass
#print axioms JsProof.Test262.TypedImmutableDataView.verified
#print axioms JsProof.Test262.TypedImmutableDataView.Pass.replay
#print axioms JsProof.Test262.TypedImmutableDataView.Pass.effects
