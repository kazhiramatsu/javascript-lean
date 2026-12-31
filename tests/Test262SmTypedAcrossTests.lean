import Test262SmTypedAcross
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedAcross.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var g=$262.createRealm().global;var arr=[4,2,1];\nfor(var constructor of anyTypedArrayConstructors){var tarr=new constructor(arr);\nfor(var constructor2 of anyTypedArrayConstructors){var copied=new constructor2(tarr);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);\ng.tarr=tarr;copied=g.eval(`new ${constructor2.name}(tarr);`);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);}}" = some true := by kernel_rfl
example : inspect "var g=$262.createRealm().global;var arr=[4,2,1];\nfor(var constructor of anyTypedArrayConstructors){var tarr=new constructor(arr);\nfor(var constructor2 of anyTypedArrayConstructors){var copied=new constructor2(tarr);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);\ng.tarr=tarr;copied=g.eval(`new ${constructor2.name}(arr);`);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);}}" = some false := by kernel_rfl
example : inspect "var g=$262.createRealm().global;var arr=[4,2,1];\nfor(var constructor of anyTypedArrayConstructors){var tarr=new constructor(arr);\nfor(var constructor2 of anyTypedArrayConstructors){var copied=new constructor2(tarr);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);\ng.tarr=tarr;copied=g.eval(`new ${constructor2.name}(tarr);doMore();`);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);}}" = some false := by kernel_rfl
example : inspect "var g=$262.createRealm().global;var arr=[4,2,1];\nfor(var constructor of anyTypedArrayConstructors){var tarr=new constructor(arr);\nfor(var constructor2 of anyTypedArrayConstructors){var copied=new constructor2(tarr);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);\ng.tarr=tarr;copied=g.eval(`new ${constructor.name}(tarr);`);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);}}" = none := by kernel_rfl
example : inspect "var g=$262.createRealm().global;var arr=[4,2,1];\nfor(var constructor of anyTypedArrayConstructors){var tarr=new constructor(arr);\nfor(var constructor2 of anyTypedArrayConstructors){var copied=new constructor2(tarr);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);\ncopied=g.eval(`new ${constructor2.name}(tarr);`);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);}}" = none := by kernel_rfl
example : inspect "var g=$262.createRealm().global;var arr=[4,2,1];\nfor(var constructor of anyTypedArrayConstructors){var tarr=new constructor(arr);\nfor(var constructor2 of anyTypedArrayConstructors){var copied=new constructor2(tarr);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor.BYTES_PER_ELEMENT);\ng.tarr=tarr;copied=g.eval(`new ${constructor2.name}(tarr);`);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);}}" = none := by kernel_rfl
example : inspect "var g=$262.createRealm().global;var arr=[4,256,1];\nfor(var constructor of anyTypedArrayConstructors){var tarr=new constructor(arr);\nfor(var constructor2 of anyTypedArrayConstructors){var copied=new constructor2(tarr);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);\ng.tarr=tarr;copied=g.eval(`new ${constructor2.name}(tarr);`);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);}}" = some false := by kernel_rfl
example : inspect "var g=$262.createRealm().global;var arr=[4,2,1];\nfor(var constructor of typedArrayConstructors){var tarr=new constructor(arr);\nfor(var constructor2 of anyTypedArrayConstructors){var copied=new constructor2(tarr);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);\ng.tarr=tarr;copied=g.eval(`new ${constructor2.name}(tarr);`);\nassert.sameValue(copied.buffer.byteLength,arr.length*constructor2.BYTES_PER_ELEMENT);}}" = none := by kernel_rfl

end JsProof.Test262.SmTypedAcross.Tests

#print axioms JsProof.Test262.SmTypedAcross.view
#print axioms JsProof.Test262.SmTypedAcross.block
#print axioms JsProof.Test262.SmTypedAcross.layout
#print axioms JsProof.Test262.SmTypedAcross.fits
#print axioms JsProof.Test262.SmTypedAcross.Fits
#print axioms JsProof.Test262.SmTypedAcross.fits_iff
#print axioms JsProof.Test262.SmTypedAcross.Width
#print axioms JsProof.Test262.SmTypedAcross.width
#print axioms JsProof.Test262.SmTypedAcross.bound
#print axioms JsProof.Test262.SmTypedAcross.Attached
#print axioms JsProof.Test262.SmTypedAcross.attach
#print axioms JsProof.Test262.SmTypedAcross.offset
#print axioms JsProof.Test262.SmTypedAcross.graph
#print axioms JsProof.Test262.SmTypedAcross.Instantiated
#print axioms JsProof.Test262.SmTypedAcross.instantiated
#print axioms JsProof.Test262.SmTypedAcross.finishAs
#print axioms JsProof.Test262.SmTypedAcross.Written
#print axioms JsProof.Test262.SmTypedAcross.Result
#print axioms JsProof.Test262.SmTypedAcross.Result.contents
#print axioms JsProof.Test262.SmTypedAcross.Returned
#print axioms JsProof.Test262.SmTypedAcross.returned
#print axioms JsProof.Test262.SmTypedAcross.Frame
#print axioms JsProof.Test262.SmTypedAcross.writes_frame
#print axioms JsProof.Test262.SmTypedAcross.Result.frame
#print axioms JsProof.Test262.SmTypedAcross.Via
#print axioms JsProof.Test262.SmTypedAcross.Stored
#print axioms JsProof.Test262.SmTypedAcross.store
#print axioms JsProof.Test262.SmTypedAcross.donorTag
#print axioms JsProof.Test262.SmTypedAcross.temporary
#print axioms JsProof.Test262.SmTypedAcross.sharedTag
#print axioms JsProof.Test262.SmTypedAcross.remote
#print axioms JsProof.Test262.SmTypedAcross.source
#print axioms JsProof.Test262.SmTypedAcross.base
#print axioms JsProof.Test262.SmTypedAcross.localView
#print axioms JsProof.Test262.SmTypedAcross.peer
#print axioms JsProof.Test262.SmTypedAcross.Separate
#print axioms JsProof.Test262.SmTypedAcross.apart
#print axioms JsProof.Test262.SmTypedAcross.Pair
#print axioms JsProof.Test262.SmTypedAcross.pair
#print axioms JsProof.Test262.SmTypedAcross.lex
#print axioms JsProof.Test262.SmTypedAcross.Program
#print axioms JsProof.Test262.SmTypedAcross.Program.input
#print axioms JsProof.Test262.SmTypedAcross.loop
#print axioms JsProof.Test262.SmTypedAcross.expect
#print axioms JsProof.Test262.SmTypedAcross.parse
#print axioms JsProof.Test262.SmTypedAcross.generates
#print axioms JsProof.Test262.SmTypedAcross.approved
#print axioms JsProof.Test262.SmTypedAcross.Checked
#print axioms JsProof.Test262.SmTypedAcross.checked_iff
#print axioms JsProof.Test262.SmTypedAcross.Checked.each
#print axioms JsProof.Test262.SmTypedAcross.Checked.length
#print axioms JsProof.Test262.SmTypedAcross.slot
#print axioms JsProof.Test262.SmTypedAcross.globalObject
#print axioms JsProof.Test262.SmTypedAcross.environment
#print axioms JsProof.Test262.SmTypedAcross.Published
#print axioms JsProof.Test262.SmTypedAcross.published
#print axioms JsProof.Test262.SmTypedAcross.step
#print axioms JsProof.Test262.SmTypedAcross.peerEval
#print axioms JsProof.Test262.SmTypedAcross.script_done
#print axioms JsProof.Test262.SmTypedAcross.lookup
#print axioms JsProof.Test262.SmTypedAcross.Donor
#print axioms JsProof.Test262.SmTypedAcross.donor
#print axioms JsProof.Test262.SmTypedAcross.Matched
#print axioms JsProof.Test262.SmTypedAcross.matched
#print axioms JsProof.Test262.SmTypedAcross.Matched.shared
#print axioms JsProof.Test262.SmTypedAcross.Matched.sameValue
#print axioms JsProof.Test262.SmTypedAcross.Visit
#print axioms JsProof.Test262.SmTypedAcross.Swept
#print axioms JsProof.Test262.SmTypedAcross.sweep
#print axioms JsProof.Test262.SmTypedAcross.Row
#print axioms JsProof.Test262.SmTypedAcross.row
#print axioms JsProof.Test262.SmTypedAcross.Runs
#print axioms JsProof.Test262.SmTypedAcross.approved_iff
#print axioms JsProof.Test262.SmTypedAcross.Runs.concrete
#print axioms JsProof.Test262.SmTypedAcross.counts
#print axioms JsProof.Test262.SmTypedAcross.Pass
#print axioms JsProof.Test262.SmTypedAcross.verified
#print axioms JsProof.Test262.SmTypedAcross.Pass.replay
