import Test262SmArraySubclass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmArraySubclass.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : Runs ⟨"Sample",50000,[97,98],true⟩ := approved_iff.mp (by kernel_rfl)
example : ¬ Runs ⟨"Bad",2,[],false⟩ := by
  intro run
  cases run.2.1
example : JsProof.Objects.Arrays.lengthOf (inner (some .undef) 0) = some (1,true) :=
  (entries (some .undef) 0).2.1

example : inspect "class B extends Array{} function look(xs){for(let x of xs){assert.sameValue(Object.getPrototypeOf(x),B.prototype);}} var out=[];for(var j=0;j<2;j++) out.push(new B(1));look(out);out[0].nonIndexedProp='note';out.push(new B(1));look(out);" = some true := by kernel_rfl
example : inspect "class B extends Array{} function look(xs){for(let x of xs){assert.sameValue(Object.getPrototypeOf(x),Array.prototype);}} var out=[];for(var j=0;j<2;j++) out.push(new B(1));look(out);out[0].nonIndexedProp='note';out.push(new B(1));look(out);" = some false := by kernel_rfl
example : inspect "class B extends Array{} function look(xs){for(let x of xs){assert.sameValue(Object.getPrototypeOf(x),B.prototype);}} var out=[];for(var j=0;j<0;j++) out.push(new B(1));look(out);out[0].nonIndexedProp='note';out.push(new B(1));look(out);" = some false := by kernel_rfl
example : inspect "class B extends Array{} function look(xs){for(let x of xs){assert.sameValue(Object.getPrototypeOf(x),B.prototype);}} var out=[];for(var j=0;j<4294967295;j++) out.push(new B(1));look(out);out[0].nonIndexedProp='note';out.push(new B(1));look(out);" = some false := by kernel_rfl
example : inspect "class B extends Array{} function look(xs){for(let x of x){assert.sameValue(Object.getPrototypeOf(x),B.prototype);}} var out=[];for(var j=0;j<2;j++) out.push(new B(1));look(out);out[0].nonIndexedProp='note';out.push(new B(1));look(out);" = none := by kernel_rfl
example : inspect "class B extends Array{} function look(xs){for(let x of out){assert.sameValue(Object.getPrototypeOf(x),B.prototype);}} var out=[];for(var j=0;j<2;j++) out.push(new B(1));look(out);out[0].nonIndexedProp='note';out.push(new B(1));look(out);" = none := by kernel_rfl
example : inspect "class B extends Array{} function look(xs){for(let x of xs){assert.sameValue(Object.getPrototypeOf(x),out.prototype);}} var out=[];for(var j=0;j<2;j++) out.push(new B(1));look(out);out[0].nonIndexedProp='note';out.push(new B(1));look(out);" = none := by kernel_rfl
example : inspect "class B extends Array{} function look(xs){for(let x of xs){assert.sameValue(Object.getPrototypeOf(x),B.prototype);}} var out=[];for(var j=0;j<2;j++) out.push(new B(2));look(out);out[0].nonIndexedProp='note';out.push(new B(1));look(out);" = none := by kernel_rfl
example : inspect "class B extends Array{} function look(xs){for(let x of xs){assert.sameValue(Object.getPrototypeOf(x),B.prototype);}} var out=[];for(var j=0;j<2;j++) out.push(new B(1));look(out);out[1].nonIndexedProp='note';out.push(new B(1));look(out);" = none := by kernel_rfl
example : inspect "class B extends Array{} function look(xs){for(let x of xs){assert.sameValue(Object.getPrototypeOf(x),B.prototype);}} var out=[];for(var j=0;j<2;j++) out.push(new B(1));look(out);out[0].nonIndexedProp='note';out.push(new B(1));" = none := by kernel_rfl
example : inspect "class B extends Array{} function look(xs){for(let x of xs){assert.sameValue(Object.getPrototypeOf(x),B.prototype);}} var out=[];for(var j=0;j<2;j++) out.push(new B(1));look(out);out[0].nonIndexedProp='note';out.push(new B(1));look(out);out;" = none := by kernel_rfl

end JsProof.Test262.SmArraySubclass.Tests

#print axioms JsProof.Test262.SmArraySubclass.idAt
#print axioms JsProof.Test262.SmArraySubclass.slotAt
#print axioms JsProof.Test262.SmArraySubclass.Dense
#print axioms JsProof.Test262.SmArraySubclass.empty
#print axioms JsProof.Test262.SmArraySubclass.exact_size
#print axioms JsProof.Test262.SmArraySubclass.Dense.size
#print axioms JsProof.Test262.SmArraySubclass.nonindex
#print axioms JsProof.Test262.SmArraySubclass.Dense.methodAbsent
#print axioms JsProof.Test262.SmArraySubclass.Dense.free
#print axioms JsProof.Test262.SmArraySubclass.extended
#print axioms JsProof.Test262.SmArraySubclass.appended
#print axioms JsProof.Test262.SmArraySubclass.indexed_write
#print axioms JsProof.Test262.SmArraySubclass.explicit_length
#print axioms JsProof.Test262.SmArraySubclass.appended_read
#print axioms JsProof.Test262.SmArraySubclass.Dense.append
#print axioms JsProof.Test262.SmArraySubclass.subclass
#print axioms JsProof.Test262.SmArraySubclass.initial
#print axioms JsProof.Test262.SmArraySubclass.child
#print axioms JsProof.Test262.SmArraySubclass.shared
#print axioms JsProof.Test262.SmArraySubclass.Stable
#print axioms JsProof.Test262.SmArraySubclass.created
#print axioms JsProof.Test262.SmArraySubclass.Stable.framed
#print axioms JsProof.Test262.SmArraySubclass.Stable.allocated
#print axioms JsProof.Test262.SmArraySubclass.Stable.changed
#print axioms JsProof.Test262.SmArraySubclass.read
#print axioms JsProof.Test262.SmArraySubclass.Stable.read
#print axioms JsProof.Test262.SmArraySubclass.construct
#print axioms JsProof.Test262.SmArraySubclass.plan
#print axioms JsProof.Test262.SmArraySubclass.grow
#print axioms JsProof.Test262.SmArraySubclass.Made
#print axioms JsProof.Test262.SmArraySubclass.Stable.make
#print axioms JsProof.Test262.SmArraySubclass.field
#print axioms JsProof.Test262.SmArraySubclass.inner
#print axioms JsProof.Test262.SmArraySubclass.entries
#print axioms JsProof.Test262.SmArraySubclass.Roster
#print axioms JsProof.Test262.SmArraySubclass.Roster.allocated
#print axioms JsProof.Test262.SmArraySubclass.Roster.readLength
#print axioms JsProof.Test262.SmArraySubclass.Roster.atIndex
#print axioms JsProof.Test262.SmArraySubclass.Roster.push
#print axioms JsProof.Test262.SmArraySubclass.Roster.iterator
#print axioms JsProof.Test262.SmArraySubclass.Roster.compare
#print axioms JsProof.Test262.SmArraySubclass.Live
#print axioms JsProof.Test262.SmArraySubclass.begin
#print axioms JsProof.Test262.SmArraySubclass.absent_index
#print axioms JsProof.Test262.SmArraySubclass.Roster.unoccupied
#print axioms JsProof.Test262.SmArraySubclass.commit
#print axioms JsProof.Test262.SmArraySubclass.Pushed
#print axioms JsProof.Test262.SmArraySubclass.id_late
#print axioms JsProof.Test262.SmArraySubclass.Roster.pushed
#print axioms JsProof.Test262.SmArraySubclass.Roster.advance
#print axioms JsProof.Test262.SmArraySubclass.pushed_size
#print axioms JsProof.Test262.SmArraySubclass.Action
#print axioms JsProof.Test262.SmArraySubclass.fill
#print axioms JsProof.Test262.SmArraySubclass.changed
#print axioms JsProof.Test262.SmArraySubclass.Tagged
#print axioms JsProof.Test262.SmArraySubclass.Roster.tag
#print axioms JsProof.Test262.SmArraySubclass.edited
#print axioms JsProof.Test262.SmArraySubclass.layout
#print axioms JsProof.Test262.SmArraySubclass.state
#print axioms JsProof.Test262.SmArraySubclass.liveStep
#print axioms JsProof.Test262.SmArraySubclass.finalStep
#print axioms JsProof.Test262.SmArraySubclass.plain_read
#print axioms JsProof.Test262.SmArraySubclass.Roster.measured
#print axioms JsProof.Test262.SmArraySubclass.Roster.resume
#print axioms JsProof.Test262.SmArraySubclass.Roster.exhaust
#print axioms JsProof.Test262.SmArraySubclass.Check
#print axioms JsProof.Test262.SmArraySubclass.Roster.check
#print axioms JsProof.Test262.SmArraySubclass.Walk
#print axioms JsProof.Test262.SmArraySubclass.Walk.retains
#print axioms JsProof.Test262.SmArraySubclass.Walk.temporary
#print axioms JsProof.Test262.SmArraySubclass.Roster.walk
#print axioms JsProof.Test262.SmArraySubclass.arena
#print axioms JsProof.Test262.SmArraySubclass.Observed
#print axioms JsProof.Test262.SmArraySubclass.Live.observed
#print axioms JsProof.Test262.SmArraySubclass.lex
#print axioms JsProof.Test262.SmArraySubclass.Program
#print axioms JsProof.Test262.SmArraySubclass.inspector
#print axioms JsProof.Test262.SmArraySubclass.append
#print axioms JsProof.Test262.SmArraySubclass.parse
#print axioms JsProof.Test262.SmArraySubclass.expected
#print axioms JsProof.Test262.SmArraySubclass.value
#print axioms JsProof.Test262.SmArraySubclass.approved
#print axioms JsProof.Test262.SmArraySubclass.Complete
#print axioms JsProof.Test262.SmArraySubclass.Runs
#print axioms JsProof.Test262.SmArraySubclass.compare_iff
#print axioms JsProof.Test262.SmArraySubclass.approved_iff
#print axioms JsProof.Test262.SmArraySubclass.wrong_parent
#print axioms JsProof.Test262.SmArraySubclass.Pass
#print axioms JsProof.Test262.SmArraySubclass.verified
#print axioms JsProof.Test262.SmArraySubclass.Pass.replay
