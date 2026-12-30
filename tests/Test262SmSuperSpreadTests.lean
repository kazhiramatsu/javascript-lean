import Test262SmSuperSpread
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperSpread.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : method hidden 4 symbol 5 = false := by kernel_rfl
example : method initial 4 symbol 5 = true := by kernel_rfl
example : ((array hidden []).bind fun pair => spread pair.2 pair.1 0).isSome = false := by kernel_rfl
example : ((array initial [GeneratorMeta.num 2]).bind fun pair =>
  spread pair.2 pair.1 0).isSome = false := by kernel_rfl
example : ((array initial [GeneratorMeta.num 2]).bind fun pair =>
  spread pair.2 pair.1 1).isSome = true := by kernel_rfl
example : inspect "Array.prototype[Symbol.iterator]=function*(){throw new Error(\"never\");}; class Parent {constructor(a,b){assert.sameValue(a,3);assert.sameValue(b,5);}};class Forward extends Parent {};new Forward(3,5);" = some true := by kernel_rfl
example : inspect "class root{constructor(a,b,c){assert.sameValue(a,7);assert.sameValue(b,1);assert.sameValue(c,9);this.calledBase=true;}}class first extends root{constructor(seq){super(...seq);}}assert.sameValue(new first([7,1,9]).calledBase,true);class second extends root{constructor(...vs){super(...vs);}}assert.sameValue(new second(7,1,9).calledBase,true);" = some true := by kernel_rfl
example : inspect "Array.prototype[Symbol.iterator]=function*(){throw new Error(\"never\");}; class Parent {constructor(a,b){assert.sameValue(a,3);assert.sameValue(b,5);}};class Forward extends Parent {};new Forward(5,3);" = some false := by kernel_rfl
example : inspect "Array.prototype[Symbol.iterator]=function*(){throw\nnew Error(\"never\");}; class Parent {constructor(a,b){assert.sameValue(a,3);assert.sameValue(b,5);}};class Forward extends Parent {};new Forward(3,5);" = none := by kernel_rfl
example : inspect "Array.prototype[Symbol.toStringTag]=function*(){throw new Error(\"never\");}; class Parent {constructor(a,b){assert.sameValue(a,3);assert.sameValue(b,5);}};class Forward extends Parent {};new Forward(3,5);" = none := by kernel_rfl
example : inspect "Array.prototype[Symbol.iterator]=function*(){throw new Error(\"never\");}; class Parent {constructor(a,b){assert.sameValue(a,3);assert.sameValue(b,5);}};class Parent extends Parent {};new Forward(3,5);" = none := by kernel_rfl
example : inspect "class root{constructor(a,b,c){assert.sameValue(a,7);assert.sameValue(b,1);assert.sameValue(c,9);this.calledBase=true;}}class first extends root{constructor(seq){super(. . .seq);}}assert.sameValue(new first([7,1,9]).calledBase,true);class second extends root{constructor(...vs){super(...vs);}}assert.sameValue(new second(7,1,9).calledBase,true);" = none := by kernel_rfl
example : inspect "class root{constructor(a,b,c){assert.sameValue(a,7);assert.sameValue(b,1);assert.sameValue(c,9);this.calledBase=true;}}class first extends root{constructor(seq){super(...seq);}}assert.sameValue(new first([7,1,9]).calledBase,true);class second extends root{constructor(vs){super(...vs);}}assert.sameValue(new second(7,1,9).calledBase,true);" = none := by kernel_rfl
example : inspect "class root{constructor(a,b,c){assert.sameValue(a,7);assert.sameValue(b,1);assert.sameValue(c,9);this.calledBase=true;}}class first extends root{constructor(seq){super(...vs);}}assert.sameValue(new first([7,1,9]).calledBase,true);class second extends root{constructor(...vs){super(...vs);}}assert.sameValue(new second(7,1,9).calledBase,true);" = none := by kernel_rfl
example : inspect "class root{constructor(a,b,c){assert.sameValue(a,7);assert.sameValue(b,1);assert.sameValue(c,9);this.calledBase=true;}}class first extends root{constructor(seq){super(...seq);}}assert.sameValue(new first([7,9,1]).calledBase,true);class second extends root{constructor(...vs){super(...vs);}}assert.sameValue(new second(7,1,9).calledBase,true);" = some false := by kernel_rfl
example : inspect "class root{constructor(a,b,c){assert.sameValue(a,7);assert.sameValue(b,1);assert.sameValue(c,9);this.calledBase=true;}}class first extends root{constructor(seq){super(...seq);}}assert.sameValue(new first([7,1,9]).calledBase,true);class second extends root{constructor(...vs){super(...vs);}}assert.sameValue(new second(1,7,9).calledBase,true);" = some false := by kernel_rfl
example : inspect "class root{constructor(a,b,c){assert.sameValue(a,7);assert.sameValue(b,1);assert.sameValue(c,9);this.calledBase=false;}}class first extends root{constructor(seq){super(...seq);}}assert.sameValue(new first([7,1,9]).calledBase,true);class second extends root{constructor(...vs){super(...vs);}}assert.sameValue(new second(7,1,9).calledBase,true);" = none := by kernel_rfl
example : inspect "class root{constructor(a,b,c){assert.sameValue(a,7);assert.sameValue(b,1);assert.sameValue(c,9);this.calledBase=true;}}class first extends root{constructor(seq){super(...seq);}}assert.sameValue(new first([7,1,9]).calledBase,true);class second extends root{constructor( ...arg){super(...vs);}}assert.sameValue(new second(7,1,9).calledBase,true);" = none := by kernel_rfl

end JsProof.Test262.SmSuperSpread.Tests

#print axioms JsProof.Test262.SmSuperSpread.symbol
#print axioms JsProof.Test262.SmSuperSpread.layout
#print axioms JsProof.Test262.SmSuperSpread.arrayProto
#print axioms JsProof.Test262.SmSuperSpread.iteratorProto
#print axioms JsProof.Test262.SmSuperSpread.iterator
#print axioms JsProof.Test262.SmSuperSpread.initial
#print axioms JsProof.Test262.SmSuperSpread.array
#print axioms JsProof.Test262.SmSuperSpread.Allocated
#print axioms JsProof.Test262.SmSuperSpread.array_iff
#print axioms JsProof.Test262.SmSuperSpread.method
#print axioms JsProof.Test262.SmSuperSpread.method_iff
#print axioms JsProof.Test262.SmSuperSpread.start
#print axioms JsProof.Test262.SmSuperSpread.spread
#print axioms JsProof.Test262.SmSuperSpread.Spread
#print axioms JsProof.Test262.SmSuperSpread.spread_iff
#print axioms JsProof.Test262.SmSuperSpread.Spread.gets
#print axioms JsProof.Test262.SmSuperSpread.live
#print axioms JsProof.Test262.SmSuperSpread.Spread.done
#print axioms JsProof.Test262.SmSuperSpread.dots
#print axioms JsProof.Test262.SmSuperSpread.piece
#print axioms JsProof.Test262.SmSuperSpread.scheme
#print axioms JsProof.Test262.SmSuperSpread.lex
#print axioms JsProof.Test262.SmSuperSpread.Child
#print axioms JsProof.Test262.SmSuperSpread.Family
#print axioms JsProof.Test262.SmSuperSpread.Program
#print axioms JsProof.Test262.SmSuperSpread.cls
#print axioms JsProof.Test262.SmSuperSpread.number
#print axioms JsProof.Test262.SmSuperSpread.same
#print axioms JsProof.Test262.SmSuperSpread.values
#print axioms JsProof.Test262.SmSuperSpread.base
#print axioms JsProof.Test262.SmSuperSpread.header
#print axioms JsProof.Test262.SmSuperSpread.implicitBody
#print axioms JsProof.Test262.SmSuperSpread.oneChild
#print axioms JsProof.Test262.SmSuperSpread.explicitBody
#print axioms JsProof.Test262.SmSuperSpread.parse
#print axioms JsProof.Test262.SmSuperSpread.writes
#print axioms JsProof.Test262.SmSuperSpread.checks
#print axioms JsProof.Test262.SmSuperSpread.Matches
#print axioms JsProof.Test262.SmSuperSpread.checks_iff
#print axioms JsProof.Test262.SmSuperSpread.code
#print axioms JsProof.Test262.SmSuperSpread.builder
#print axioms JsProof.Test262.SmSuperSpread.Built
#print axioms JsProof.Test262.SmSuperSpread.build_iff
#print axioms JsProof.Test262.SmSuperSpread.Effect
#print axioms JsProof.Test262.SmSuperSpread.code_effect
#print axioms JsProof.Test262.SmSuperSpread.Built.effects
#print axioms JsProof.Test262.SmSuperSpread.install
#print axioms JsProof.Test262.SmSuperSpread.define
#print axioms JsProof.Test262.SmSuperSpread.Defined
#print axioms JsProof.Test262.SmSuperSpread.define_iff
#print axioms JsProof.Test262.SmSuperSpread.Defined.links
#print axioms JsProof.Test262.SmSuperSpread.arity
#print axioms JsProof.Test262.SmSuperSpread.incoming
#print axioms JsProof.Test262.SmSuperSpread.Bound
#print axioms JsProof.Test262.SmSuperSpread.allocated_iff
#print axioms JsProof.Test262.SmSuperSpread.arguments
#print axioms JsProof.Test262.SmSuperSpread.expand
#print axioms JsProof.Test262.SmSuperSpread.Expanded
#print axioms JsProof.Test262.SmSuperSpread.expand_iff
#print axioms JsProof.Test262.SmSuperSpread.Expanded.called
#print axioms JsProof.Test262.SmSuperSpread.step
#print axioms JsProof.Test262.SmSuperSpread.Step
#print axioms JsProof.Test262.SmSuperSpread.step_iff
#print axioms JsProof.Test262.SmSuperSpread.poison
#print axioms JsProof.Test262.SmSuperSpread.dormant
#print axioms JsProof.Test262.SmSuperSpread.hidden
#print axioms JsProof.Test262.SmSuperSpread.Changed
#print axioms JsProof.Test262.SmSuperSpread.changed
#print axioms JsProof.Test262.SmSuperSpread.poisoned
#print axioms JsProof.Test262.SmSuperSpread.plan
#print axioms JsProof.Test262.SmSuperSpread.send
#print axioms JsProof.Test262.SmSuperSpread.Sent
#print axioms JsProof.Test262.SmSuperSpread.send_iff
#print axioms JsProof.Test262.SmSuperSpread.resolves
#print axioms JsProof.Test262.SmSuperSpread.Sent.forwarded
#print axioms JsProof.Test262.SmSuperSpread.Sent.preserved
#print axioms JsProof.Test262.SmSuperSpread.initialBase
#print axioms JsProof.Test262.SmSuperSpread.run
#print axioms JsProof.Test262.SmSuperSpread.Executed
#print axioms JsProof.Test262.SmSuperSpread.run_iff
#print axioms JsProof.Test262.SmSuperSpread.implicit_result
#print axioms JsProof.Test262.SmSuperSpread.approved
#print axioms JsProof.Test262.SmSuperSpread.Runs
#print axioms JsProof.Test262.SmSuperSpread.approved_iff
#print axioms JsProof.Test262.SmSuperSpread.Pass
#print axioms JsProof.Test262.SmSuperSpread.verified
#print axioms JsProof.Test262.SmSuperSpread.Pass.replay
