import Test262SmClassCallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassCallback.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : passes [] = false := by kernel_rfl
example : passes [(.undef,JsProof.Test262.GeneratorMeta.num 13)] = false := by kernel_rfl
example : passes [(JsProof.Test262.GeneratorMeta.num 5,JsProof.Test262.GeneratorMeta.num 5),(JsProof.Test262.GeneratorMeta.num 1,JsProof.Test262.GeneratorMeta.num 3)] = true := by kernel_rfl
example : args = [.primitive (.text [97]),JsProof.Test262.GeneratorMeta.num 0,.primitive (.text [97])] := by kernel_rfl

example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[ch]}};assert.throws(TypeError,()=>'a'.replace(/a/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}applyOne();compare();" = some true := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[ch];}};assert.throws(TypeError,()=>'a'.replace(/a/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}applyOne();compare();" = some true := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[ch]}};assert.throws(TypeError,()=>'a'.replace(/a/g,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}applyOne();compare();" = none := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[ch]}};assert.throws(TypeError,()=>'a'.replace(/b/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}applyOne();compare();" = none := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[ch]}};assert.throws(TypeError,()=>'x'.replace(/a/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}applyOne();compare();" = none := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[A]}};assert.throws(TypeError,()=>'a'.replace(/a/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}applyOne();compare();" = none := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return\nbox[ch]}};assert.throws(TypeError,()=>'a'.replace(/a/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}applyOne();compare();" = none := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[ch]}};assert.throws(TypeError,()=>'a'.replace(/a/,R));}function compare(){class C{constructor(lhs,lhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}applyOne();compare();" = none := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[ch]}};assert.throws(TypeError,()=>'a'.replace(/a/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(R));}applyOne();compare();" = none := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[ch]}};assert.throws(TypeError,()\n=>'a'.replace(/a/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}applyOne();compare();" = none := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[ch]}};assert.throws(TypeError,()=>'a'.replace(/a/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[1,undefined,2].sort(C));}applyOne();compare();" = none := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class R{constructor(ch){return box[ch]}};assert.throws(TypeError,()=>'a'.replace(/a/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}compare();applyOne();" = none := by kernel_rfl
example : inspect "function applyOne(){var box={a:'Z'};class TypeError{constructor(ch){return box[ch]}};assert.throws(TypeError,()=>'a'.replace(/a/,R));}function compare(){class C{constructor(lhs,rhs){return lhs-rhs;}}assert.throws(TypeError,()=>[9,9,0].sort(C));}applyOne();compare();" = none := by kernel_rfl

end JsProof.Test262.SmClassCallback.Tests

#print axioms JsProof.Test262.SmClassCallback.atom
#print axioms JsProof.Test262.SmClassCallback.piece
#print axioms JsProof.Test262.SmClassCallback.scheme
#print axioms JsProof.Test262.SmClassCallback.lex
#print axioms JsProof.Test262.SmClassCallback.Program
#print axioms JsProof.Test262.SmClassCallback.block
#print axioms JsProof.Test262.SmClassCallback.entry
#print axioms JsProof.Test262.SmClassCallback.close
#print axioms JsProof.Test262.SmClassCallback.parse
#print axioms JsProof.Test262.SmClassCallback.Program.items
#print axioms JsProof.Test262.SmClassCallback.subject
#print axioms JsProof.Test262.SmClassCallback.material
#print axioms JsProof.Test262.SmClassCallback.params
#print axioms JsProof.Test262.SmClassCallback.args
#print axioms JsProof.Test262.SmClassCallback.arguments
#print axioms JsProof.Test262.SmClassCallback.literal
#print axioms JsProof.Test262.SmClassCallback.matcher
#print axioms JsProof.Test262.SmClassCallback.start
#print axioms JsProof.Test262.SmClassCallback.code
#print axioms JsProof.Test262.SmClassCallback.request
#print axioms JsProof.Test262.SmClassCallback.record
#print axioms JsProof.Test262.SmClassCallback.result
#print axioms JsProof.Test262.SmClassCallback.index
#print axioms JsProof.Test262.SmClassCallback.Matched
#print axioms JsProof.Test262.SmClassCallback.matched
#print axioms JsProof.Test262.SmClassCallback.Blocked
#print axioms JsProof.Test262.SmClassCallback.denied
#print axioms JsProof.Test262.SmClassCallback.entryMap
#print axioms JsProof.Test262.SmClassCallback.installed
#print axioms JsProof.Test262.SmClassCallback.Replaced
#print axioms JsProof.Test262.SmClassCallback.replaced
#print axioms JsProof.Test262.SmClassCallback.base
#print axioms JsProof.Test262.SmClassCallback.itemsObject
#print axioms JsProof.Test262.SmClassCallback.heap
#print axioms JsProof.Test262.SmClassCallback.observed
#print axioms JsProof.Test262.SmClassCallback.Collected
#print axioms JsProof.Test262.SmClassCallback.collected
#print axioms JsProof.Test262.SmClassCallback.present
#print axioms JsProof.Test262.SmClassCallback.Stopped
#print axioms JsProof.Test262.SmClassCallback.stopped
#print axioms JsProof.Test262.SmClassCallback.nonempty_iff
#print axioms JsProof.Test262.SmClassCallback.passes
#print axioms JsProof.Test262.SmClassCallback.pass_iff
#print axioms JsProof.Test262.SmClassCallback.sample
#print axioms JsProof.Test262.SmClassCallback.admitted
#print axioms JsProof.Test262.SmClassCallback.Runs
#print axioms JsProof.Test262.SmClassCallback.approved
#print axioms JsProof.Test262.SmClassCallback.approved_iff
#print axioms JsProof.Test262.SmClassCallback.Pass
#print axioms JsProof.Test262.SmClassCallback.verified
#print axioms JsProof.Test262.SmClassCallback.Pass.replay
