import Test262SmSuperIteration
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperIteration.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class A{constructor(){let hits=0;for(super.prop in {prop1:8,prop2:9})hits++;assert.sameValue(this.prop,'prop2');assert.sameValue(hits,2)}}new A();({testForOf(){let hits=0;for(super['prop'] of [3,7])hits++;assert.sameValue(this.prop,7);assert.sameValue(hits,2)}}).testForOf()" = some true := by kernel_rfl
example : inspect "class A{constructor(){let hits=0;for(super.prop in {prop1:8,prop2:9})hits++;assert.sameValue(this.prop,'prop1');assert.sameValue(hits,2)}}new A();({testForOf(){let hits=0;for(super['prop'] of [3,7])hits++;assert.sameValue(this.prop,7);assert.sameValue(hits,2)}}).testForOf()" = some false := by kernel_rfl
example : inspect "class A{constructor(){let hits=0;for(super.prop in {prop1:8,prop2:9})hits++;assert.sameValue(this.prop,'prop2');assert.sameValue(hits,2)}}new A();({testForOf(){let hits=0;for(super['prop'] of [3,7])hits++;assert.sameValue(this.prop,8);assert.sameValue(hits,2)}}).testForOf()" = some false := by kernel_rfl
example : inspect "class A{constructor(){let hits=0;for(super.prop in {prop1:8,prop2:9})hits++;assert.sameValue(this.prop,'prop2');assert.sameValue(hits,1)}}new A();({testForOf(){let hits=0;for(super['prop'] of [3,7])hits++;assert.sameValue(this.prop,7);assert.sameValue(hits,2)}}).testForOf()" = some false := by kernel_rfl
example : inspect "class A{constructor(){let hits=0;for(super.prop in {prop1:8,prop2:9})hits\n++;assert.sameValue(this.prop,'prop2');assert.sameValue(hits,2)}}new A();({testForOf(){let hits=0;for(super['prop'] of [3,7])hits++;assert.sameValue(this.prop,7);assert.sameValue(hits,2)}}).testForOf()" = none := by kernel_rfl
example : inspect "class A{constructor(){let hits=0;for(super.prop in {prop1:8,prop2:9})hits++;assert.sameValue(this.prop,'prop2');assert.sameValue(hits,2)}}new A();({testForOf(){let hits=0;for(this.prop of [3,7])hits++;assert.sameValue(this.prop,7);assert.sameValue(hits,2)}}).testForOf()" = none := by kernel_rfl
example : inspect "class A{constructor(){let hits=0;for(super.prop in {prop1:8,prop2:9})hits++;assert.sameValue(this.prop,'prop2');assert.sameValue(hits,2)}}new A();({testForOf(){let hits=0;for(super['prop'] of [3,7,7])hits++;assert.sameValue(this.prop,7);assert.sameValue(hits,2)}}).testForOf()" = none := by kernel_rfl
example : inspect "class A{constructor(){let hits=0;for(super.prop in {prop1:8,prop2:9})hits++;assert.sameValue(this.prop,'prop2');assert.sameValue(hits,2)}}new A();({testForOf(){let hits=0;for(super['prop'] of [3,7])hits++;assert.sameValue(this.prop,7);assert.sameValue(hits,2)}}).testForOf();other()" = none := by kernel_rfl

end JsProof.Test262.SmSuperIteration.Tests

#print axioms JsProof.Test262.SmSuperIteration.lex
#print axioms JsProof.Test262.SmSuperIteration.Program
#print axioms JsProof.Test262.SmSuperIteration.prelude
#print axioms JsProof.Test262.SmSuperIteration.startBody
#print axioms JsProof.Test262.SmSuperIteration.count
#print axioms JsProof.Test262.SmSuperIteration.parse
#print axioms JsProof.Test262.SmSuperIteration.Written
#print axioms JsProof.Test262.SmSuperIteration.written
#print axioms JsProof.Test262.SmSuperIteration.loopAssign
#print axioms JsProof.Test262.SmSuperIteration.Hit
#print axioms JsProof.Test262.SmSuperIteration.Hit.run
#print axioms JsProof.Test262.SmSuperIteration.Keys.source
#print axioms JsProof.Test262.SmSuperIteration.Keys.cl
#print axioms JsProof.Test262.SmSuperIteration.Keys.start
#print axioms JsProof.Test262.SmSuperIteration.Keys.before
#print axioms JsProof.Test262.SmSuperIteration.Keys.cell
#print axioms JsProof.Test262.SmSuperIteration.Keys.updated
#print axioms JsProof.Test262.SmSuperIteration.Keys.middle
#print axioms JsProof.Test262.SmSuperIteration.Keys.done
#print axioms JsProof.Test262.SmSuperIteration.Keys.body
#print axioms JsProof.Test262.SmSuperIteration.Keys.keys
#print axioms JsProof.Test262.SmSuperIteration.Keys.first
#print axioms JsProof.Test262.SmSuperIteration.Keys.second
#print axioms JsProof.Test262.SmSuperIteration.Keys.execute
#print axioms JsProof.Test262.SmSuperIteration.Keys.Trace
#print axioms JsProof.Test262.SmSuperIteration.Keys.ran
#print axioms JsProof.Test262.SmSuperIteration.Items.home
#print axioms JsProof.Test262.SmSuperIteration.Items.method
#print axioms JsProof.Test262.SmSuperIteration.Items.source
#print axioms JsProof.Test262.SmSuperIteration.Items.begin
#print axioms JsProof.Test262.SmSuperIteration.Items.allocated
#print axioms JsProof.Test262.SmSuperIteration.Items.before
#print axioms JsProof.Test262.SmSuperIteration.Items.cell
#print axioms JsProof.Test262.SmSuperIteration.Items.yielded
#print axioms JsProof.Test262.SmSuperIteration.Items.middle
#print axioms JsProof.Test262.SmSuperIteration.Items.done
#print axioms JsProof.Test262.SmSuperIteration.Items.cursor
#print axioms JsProof.Test262.SmSuperIteration.Items.emitted
#print axioms JsProof.Test262.SmSuperIteration.Items.finish
#print axioms JsProof.Test262.SmSuperIteration.Items.Pulled
#print axioms JsProof.Test262.SmSuperIteration.Items.pulled
#print axioms JsProof.Test262.SmSuperIteration.Items.measure
#print axioms JsProof.Test262.SmSuperIteration.Items.item
#print axioms JsProof.Test262.SmSuperIteration.Items.first
#print axioms JsProof.Test262.SmSuperIteration.Items.second
#print axioms JsProof.Test262.SmSuperIteration.Items.Trace
#print axioms JsProof.Test262.SmSuperIteration.Items.ran
#print axioms JsProof.Test262.SmSuperIteration.approved
#print axioms JsProof.Test262.SmSuperIteration.Runs
#print axioms JsProof.Test262.SmSuperIteration.approved_iff
#print axioms JsProof.Test262.SmSuperIteration.Pass
#print axioms JsProof.Test262.SmSuperIteration.verified
#print axioms JsProof.Test262.SmSuperIteration.Pass.replay
