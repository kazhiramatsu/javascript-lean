import Test262SmClassEnvironments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassEnvironments.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

def write (n : String) : Assign := ⟨"A",n,2⟩
def pairValid (right : String) := Loop.ok ⟨write "A",write right,"x"⟩
example : pairValid "A" = true := by kernel_rfl
example : pairValid "B" = false := by kernel_rfl
example : decode true (GeneratorMeta.ascii "(class X{constructor(){}[X](){}})") = some "X" := by kernel_rfl
example : decode false (GeneratorMeta.ascii "(class X{constructor(){}[X](){}})") = none := by kernel_rfl
example : decode false (GeneratorMeta.ascii "class X{constructor(){}[Y](){}}") = none := by kernel_rfl
example : decode false (GeneratorMeta.ascii "class X{constructor(){}[X](){}};42") = none := by kernel_rfl
example : comparison ⟨"P","Q","P","Q",false⟩ = some false := by kernel_rfl
example : comparison ⟨"P","P","P","P",true⟩ = some true := by kernel_rfl
example : comparison ⟨"P","Q","V","Q",false⟩ = none := by kernel_rfl
example : dispatchAt ⟨"A",[33],"A",4,"A",4⟩ = some (.returned (GeneratorMeta.num 4)) := by kernel_rfl
example : dispatchAt ⟨"A",[33],"B",4,"A",4⟩ = some (.raised [33]) := by kernel_rfl
example : Alias.ok ⟨"X","Y",4,3⟩ = false := by kernel_rfl
example : Alias.ok ⟨"X","X",4,4⟩ = false := by kernel_rfl

example : inspect "class Holder{ constructor(){} tryBreak(){Holder=3}}\nfor(let it of [Holder,class Companion{constructor(){}tryBreak(){Companion=5}}])assert.throws(TypeError,()=>new it().tryBreak());\n{class T{constructor(){};tryBreak(){T=7;}}\nfor(let z of [T,class U{constructor(){}tryBreak(){U=9}}])assert.throws(TypeError,()=>new z().tryBreak());}\nassert.throws(ReferenceError,()=>eval(`class W {\nconstructor(){};[W](){}\n}`));\nassert.throws(ReferenceError,()=>eval(\"(class Y{constructor(){}[Y](){}})\"));\n{class C{constructor(){} test(){class D{constructor(){}test(){return C===D}}return new D().test()}}assert.sameValue(new C().test(),false);\nassert.sameValue(new class A{constructor(){} test(){return new class A{constructor(){}test(){return A===A;}}().test()}}().test(),true);}\n{class P{constructor(){}test(P){return P;}}assert.sameValue(new P().test(9),9);\nassert.sameValue(new class A{constructor(){}test(v){return v}}().test(5),5);}\nclass Original{constructor(){} static method(){throw new Error(\"oops\")}}\nassert.sameValue(new class Original{constructor(){}static method(){return 42;}; test(){return Original.method()}}().test(),42);\n{let saved;class V{constructor(){}f(){ assert.sameValue(V,saved);}}saved=V;V=19;assert.sameValue(V,19);new saved().f();}" = some true := by kernel_rfl
example : inspect "class Holder{ constructor(){} tryBreak(){Holder=3;fail()}}\nfor(let it of [Holder,class Companion{constructor(){}tryBreak(){Companion=5}}])assert.throws(TypeError,()=>new it().tryBreak());\n{class T{constructor(){};tryBreak()" = none := by kernel_rfl
example : inspect "" = none := by kernel_rfl

end JsProof.Test262.SmClassEnvironments.Tests

#print axioms JsProof.Test262.SmClassEnvironments.piece
#print axioms JsProof.Test262.SmClassEnvironments.scheme
#print axioms JsProof.Test262.SmClassEnvironments.lex
#print axioms JsProof.Test262.SmClassEnvironments.Assign
#print axioms JsProof.Test262.SmClassEnvironments.Loop
#print axioms JsProof.Test262.SmClassEnvironments.Nested
#print axioms JsProof.Test262.SmClassEnvironments.Parameter
#print axioms JsProof.Test262.SmClassEnvironments.Shadow
#print axioms JsProof.Test262.SmClassEnvironments.Alias
#print axioms JsProof.Test262.SmClassEnvironments.Program
#print axioms JsProof.Test262.SmClassEnvironments.beginClass
#print axioms JsProof.Test262.SmClassEnvironments.attempt
#print axioms JsProof.Test262.SmClassEnvironments.throws
#print axioms JsProof.Test262.SmClassEnvironments.call
#print axioms JsProof.Test262.SmClassEnvironments.loop
#print axioms JsProof.Test262.SmClassEnvironments.hazard
#print axioms JsProof.Test262.SmClassEnvironments.same
#print axioms JsProof.Test262.SmClassEnvironments.beginReturn
#print axioms JsProof.Test262.SmClassEnvironments.test
#print axioms JsProof.Test262.SmClassEnvironments.expressionStart
#print axioms JsProof.Test262.SmClassEnvironments.expressionEnd
#print axioms JsProof.Test262.SmClassEnvironments.classEnd
#print axioms JsProof.Test262.SmClassEnvironments.lineEnd
#print axioms JsProof.Test262.SmClassEnvironments.compareBody
#print axioms JsProof.Test262.SmClassEnvironments.nesting
#print axioms JsProof.Test262.SmClassEnvironments.parameter
#print axioms JsProof.Test262.SmClassEnvironments.pair
#print axioms JsProof.Test262.SmClassEnvironments.staticBody
#print axioms JsProof.Test262.SmClassEnvironments.shadow
#print axioms JsProof.Test262.SmClassEnvironments.aliasing
#print axioms JsProof.Test262.SmClassEnvironments.parse
#print axioms JsProof.Test262.SmClassEnvironments.Method
#print axioms JsProof.Test262.SmClassEnvironments.Method.name
#print axioms JsProof.Test262.SmClassEnvironments.Method.arity
#print axioms JsProof.Test262.SmClassEnvironments.plain
#print axioms JsProof.Test262.SmClassEnvironments.installed
#print axioms JsProof.Test262.SmClassEnvironments.shell
#print axioms JsProof.Test262.SmClassEnvironments.newReceiver
#print axioms JsProof.Test262.SmClassEnvironments.Dispatch
#print axioms JsProof.Test262.SmClassEnvironments.dispatched
#print axioms JsProof.Test262.SmClassEnvironments.inner
#print axioms JsProof.Test262.SmClassEnvironments.captured
#print axioms JsProof.Test262.SmClassEnvironments.replacement
#print axioms JsProof.Test262.SmClassEnvironments.Denied
#print axioms JsProof.Test262.SmClassEnvironments.denied_iff
#print axioms JsProof.Test262.SmClassEnvironments.roster
#print axioms JsProof.Test262.SmClassEnvironments.bases
#print axioms JsProof.Test262.SmClassEnvironments.ForOf
#print axioms JsProof.Test262.SmClassEnvironments.ordered
#print axioms JsProof.Test262.SmClassEnvironments.ordered_iff
#print axioms JsProof.Test262.SmClassEnvironments.errors
#print axioms JsProof.Test262.SmClassEnvironments.Throws
#print axioms JsProof.Test262.SmClassEnvironments.Loop.ok
#print axioms JsProof.Test262.SmClassEnvironments.throws_iff
#print axioms JsProof.Test262.SmClassEnvironments.advanced
#print axioms JsProof.Test262.SmClassEnvironments.computed
#print axioms JsProof.Test262.SmClassEnvironments.decode
#print axioms JsProof.Test262.SmClassEnvironments.Parsed
#print axioms JsProof.Test262.SmClassEnvironments.decoded_iff
#print axioms JsProof.Test262.SmClassEnvironments.pending
#print axioms JsProof.Test262.SmClassEnvironments.abrupt
#print axioms JsProof.Test262.SmClassEnvironments.atName
#print axioms JsProof.Test262.SmClassEnvironments.engine
#print axioms JsProof.Test262.SmClassEnvironments.Early
#print axioms JsProof.Test262.SmClassEnvironments.early_iff
#print axioms JsProof.Test262.SmClassEnvironments.closed
#print axioms JsProof.Test262.SmClassEnvironments.Bindings
#print axioms JsProof.Test262.SmClassEnvironments.scope
#print axioms JsProof.Test262.SmClassEnvironments.classes
#print axioms JsProof.Test262.SmClassEnvironments.PairReady
#print axioms JsProof.Test262.SmClassEnvironments.pairReady
#print axioms JsProof.Test262.SmClassEnvironments.comparison
#print axioms JsProof.Test262.SmClassEnvironments.Compared
#print axioms JsProof.Test262.SmClassEnvironments.compared_iff
#print axioms JsProof.Test262.SmClassEnvironments.twoBindings
#print axioms JsProof.Test262.SmClassEnvironments.parameterScope
#print axioms JsProof.Test262.SmClassEnvironments.Argument
#print axioms JsProof.Test262.SmClassEnvironments.argument_iff
#print axioms JsProof.Test262.SmClassEnvironments.shadows
#print axioms JsProof.Test262.SmClassEnvironments.method
#print axioms JsProof.Test262.SmClassEnvironments.staticSlot
#print axioms JsProof.Test262.SmClassEnvironments.updated
#print axioms JsProof.Test262.SmClassEnvironments.memory
#print axioms JsProof.Test262.SmClassEnvironments.Installed
#print axioms JsProof.Test262.SmClassEnvironments.installedBoth
#print axioms JsProof.Test262.SmClassEnvironments.Answer
#print axioms JsProof.Test262.SmClassEnvironments.invoke
#print axioms JsProof.Test262.SmClassEnvironments.dispatchAt
#print axioms JsProof.Test262.SmClassEnvironments.chosen
#print axioms JsProof.Test262.SmClassEnvironments.fallback
#print axioms JsProof.Test262.SmClassEnvironments.Shadowed
#print axioms JsProof.Test262.SmClassEnvironments.Shadow.ok
#print axioms JsProof.Test262.SmClassEnvironments.shadow_iff
#print axioms JsProof.Test262.SmClassEnvironments.original
#print axioms JsProof.Test262.SmClassEnvironments.Rebound
#print axioms JsProof.Test262.SmClassEnvironments.rebound
#print axioms JsProof.Test262.SmClassEnvironments.Alias.ok
#print axioms JsProof.Test262.SmClassEnvironments.Final
#print axioms JsProof.Test262.SmClassEnvironments.final_iff
#print axioms JsProof.Test262.SmClassEnvironments.comparisons
#print axioms JsProof.Test262.SmClassEnvironments.comparisons_iff
#print axioms JsProof.Test262.SmClassEnvironments.answers
#print axioms JsProof.Test262.SmClassEnvironments.answers_iff
#print axioms JsProof.Test262.SmClassEnvironments.approved
#print axioms JsProof.Test262.SmClassEnvironments.h0
#print axioms JsProof.Test262.SmClassEnvironments.h1
#print axioms JsProof.Test262.SmClassEnvironments.h2
#print axioms JsProof.Test262.SmClassEnvironments.h3
#print axioms JsProof.Test262.SmClassEnvironments.Runs
#print axioms JsProof.Test262.SmClassEnvironments.approved_iff
#print axioms JsProof.Test262.SmClassEnvironments.Runs.exceptions
#print axioms JsProof.Test262.SmClassEnvironments.Pass
#print axioms JsProof.Test262.SmClassEnvironments.verified
#print axioms JsProof.Test262.SmClassEnvironments.Pass.replay
