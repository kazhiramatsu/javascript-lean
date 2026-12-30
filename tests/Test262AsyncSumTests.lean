import Test262AsyncSum
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncSum.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def wrong : Program := ⟨Number.ofNat 12,Number.ofNat 3,Number.ofNat 16⟩
example : (driver wrong).run 2 = none := by kernel_rfl
example : ((driver wrong).run 3).map (fun w => w.tasks.unhandled) = some [2] := by kernel_rfl
example : ((driver wrong).run 3).map (fun w => w.data.callbacks) = some [] := by kernel_rfl
example : ((driver wrong).run 3).map (fun w => w.tasks.lookup 0) =
    some (some (.settled (normal (Number.ofNat 15)))) := by kernel_rfl
example : ((driver wrong).run 3).map (fun w => w.tasks.lookup 2) =
    some (some (.settled raise)) := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();},$DONE);" = some true := by kernel_rfl
example : inspect "var p=(async()=>await 0+await 0)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,0);$DONE();},$DONE);" = some true := by kernel_rfl
example : inspect "var p=(async()=>await 0+await 5)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,5);$DONE();},$DONE);" = some true := by kernel_rfl
example : inspect "var p=(async()=>await 421+await 299)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,720);$DONE();},$DONE);" = some true := by kernel_rfl
example : inspect "var p=(async()=>await 9007199254740990+await 1)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,9007199254740991);$DONE();},$DONE);" = some true := by kernel_rfl
example : inspect "var p=(async()=>await 9007199254740991+await 1)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,0);$DONE();},$DONE);" = some false := by kernel_rfl
example : inspect "var p=(async()=>await 9+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,16);$DONE();},$DONE);" = some false := by kernel_rfl
example : inspect "var p=(async()=>await 3+await 4)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,6);$DONE();},$DONE);" = some false := by kernel_rfl
example : inspect "var p=(async()=>await 1+await 2)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,9007199254740992);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 1.5+await 2)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,3);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 01+await 2)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,3);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await -1+await 2)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,1);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async\n()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()\n=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7-await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Object.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)==Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(Object)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(w){assert.sameValue(v,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(w,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();});" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE(1);},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.catch(function(v){assert.sameValue(v,15);$DONE();},$DONE);" = none := by kernel_rfl
example : inspect "var p=(async()=>await 7+await 8)();\nassert(Object.getPrototypeOf(p)===Promise.prototype);\np.then(function(v){assert.sameValue(v,15);$DONE();},$DONE);void 0;" = none := by kernel_rfl

end JsProof.Test262.AsyncSum.Tests

#print axioms JsProof.Test262.AsyncSum.arrow
#print axioms JsProof.Test262.AsyncSum.returned
#print axioms JsProof.Test262.AsyncSum.suspended
#print axioms JsProof.Test262.AsyncSum.saved
#print axioms JsProof.Test262.AsyncSum.handler
#print axioms JsProof.Test262.AsyncSum.chained
#print axioms JsProof.Test262.AsyncSum.resumed
#print axioms JsProof.Test262.AsyncSum.prototype
#print axioms JsProof.Test262.AsyncSum.Setup
#print axioms JsProof.Test262.AsyncSum.setup
#print axioms JsProof.Test262.AsyncSum.Slot
#print axioms JsProof.Test262.AsyncSum.Slot.number
#print axioms JsProof.Test262.AsyncSum.Slot.index
#print axioms JsProof.Test262.AsyncSum.retained
#print axioms JsProof.Test262.AsyncSum.injective
#print axioms JsProof.Test262.AsyncSum.Program
#print axioms JsProof.Test262.AsyncSum.Tag
#print axioms JsProof.Test262.AsyncSum.Data
#print axioms JsProof.Test262.AsyncSum.Stage
#print axioms JsProof.Test262.AsyncSum.Job
#print axioms JsProof.Test262.AsyncSum.Action
#print axioms JsProof.Test262.AsyncSum.value
#print axioms JsProof.Test262.AsyncSum.normal
#print axioms JsProof.Test262.AsyncSum.launch
#print axioms JsProof.Test262.AsyncSum.sum
#print axioms JsProof.Test262.AsyncSum.raise
#print axioms JsProof.Test262.AsyncSum.finish
#print axioms JsProof.Test262.AsyncSum.record
#print axioms JsProof.Test262.AsyncSum.resume
#print axioms JsProof.Test262.AsyncSum.valid
#print axioms JsProof.Test262.AsyncSum.driver
#print axioms JsProof.Test262.AsyncSum.history
#print axioms JsProof.Test262.AsyncSum.issued
#print axioms JsProof.Test262.AsyncSum.held
#print axioms JsProof.Test262.AsyncSum.done
#print axioms JsProof.Test262.AsyncSum.ended
#print axioms JsProof.Test262.AsyncSum.start
#print axioms JsProof.Test262.AsyncSum.waiting
#print axioms JsProof.Test262.AsyncSum.status
#print axioms JsProof.Test262.AsyncSum.agrees
#print axioms JsProof.Test262.AsyncSum.agrees_iff
#print axioms JsProof.Test262.AsyncSum.left
#print axioms JsProof.Test262.AsyncSum.right
#print axioms JsProof.Test262.AsyncSum.callback
#print axioms JsProof.Test262.AsyncSum.order
#print axioms JsProof.Test262.AsyncSum.timed
#print axioms JsProof.Test262.AsyncSum.accepted
#print axioms JsProof.Test262.AsyncSum.rejected
#print axioms JsProof.Test262.AsyncSum.approved
#print axioms JsProof.Test262.AsyncSum.Runs
#print axioms JsProof.Test262.AsyncSum.approved_iff
#print axioms JsProof.Test262.AsyncSum.unique
#print axioms JsProof.Test262.AsyncSum.Probe.Event
#print axioms JsProof.Test262.AsyncSum.Probe.Capture
#print axioms JsProof.Test262.AsyncSum.Probe.enter
#print axioms JsProof.Test262.AsyncSum.Probe.pop
#print axioms JsProof.Test262.AsyncSum.Probe.send
#print axioms JsProof.Test262.AsyncSum.Probe.handle
#print axioms JsProof.Test262.AsyncSum.Probe.engine
#print axioms JsProof.Test262.AsyncSum.Probe.path
#print axioms JsProof.Test262.AsyncSum.Probe.exit
#print axioms JsProof.Test262.AsyncSum.Probe.interleaved
#print axioms JsProof.Test262.AsyncSum.Probe.same_end
#print axioms JsProof.Test262.AsyncSum.lex
#print axioms JsProof.Test262.AsyncSum.literal
#print axioms JsProof.Test262.AsyncSum.parse
#print axioms JsProof.Test262.AsyncSum.Pass
#print axioms JsProof.Test262.AsyncSum.verified
#print axioms JsProof.Test262.AsyncSum.Pass.replay
