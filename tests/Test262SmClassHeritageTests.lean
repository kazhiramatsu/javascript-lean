import Test262SmClassHeritage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassHeritage.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.throws(TypeError,()=>eval(`class a extends Math.sin {\nconstructor(){}}`));\nassert.throws(TypeError,()=>eval(\"(class a extends Math.sin{constructor(){}})\"));\nclass basic{constructor(){}}\nclass nullExtends extends null{constructor(){}}\nvar nullExtendsExpr=class extends null{constructor(){}};\nassert.sameValue(Object.getPrototypeOf(basic),Function.prototype);\nassert.sameValue(Object.getPrototypeOf(basic.prototype),Object.prototype);\nfor(let extension of [nullExtends,nullExtendsExpr]){\n assert.sameValue(Object.getPrototypeOf(extension),Function.prototype);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),null);\n}\nvar baseMethodCalled;var staticMethodCalled;var overrideCalled;\nclass base{\n constructor(){};\n method(){baseMethodCalled=false;}\n static staticMethod(){staticMethodCalled=true;}\n override(){overrideCalled=\"fallback\"}\n}\nclass derived extends base{constructor(){super();};override(){overrideCalled=\"first\";}}\nvar derivedExpr=class extends base{constructor(){super();};override(){overrideCalled=\"first\";}};\nfor(let extension of [derived,derivedExpr]){\n baseMethodCalled=true;staticMethodCalled=false;overrideCalled=\"reset\";\n assert.sameValue(Object.getPrototypeOf(extension),base);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),base.prototype);\n (new extension()).method();\n assert.sameValue(baseMethodCalled,false);\n (new extension()).override();\n assert.sameValue(overrideCalled,\"first\");\n extension.staticMethod();\n assert.sameValue(staticMethodCalled,true);\n}\nfunction nope(){class Foo extends \"n\"{constructor(){}}}\nfunction nopeExpr(){(class extends \"e\"{constructor(){}});}\nassert.throws(TypeError,nope);assert.throws(TypeError,nopeExpr);\nnope.prototype=\"unset\";\nfunction stillNo(){class Foo extends nope{constructor(){}}}\nfunction stillNoExpr(){(class extends nope{constructor(){}});}\nassert.throws(TypeError,stillNo);assert.throws(TypeError,stillNoExpr);" = some true := by kernel_rfl
example : inspect "assert.throws(TypeError,()=>eval(`class a extends Math.sin {\nconstructor(){}}`));\nassert.throws(TypeError,()=>eval(\"(class a extends Math.sin{constructor(){}})\"));\nclass basic{constructor(){}}\nclass nullExtends extends null{constructor(){}}\nvar nullExtendsExpr=class extends null{constructor(){}};\nassert.sameValue(Object.getPrototypeOf(basic),Function.prototype);\nassert.sameValue(Object.getPrototypeOf(basic.prototype),Object.prototype);\nfor(let extension of [nullExtends,nullExtendsExpr]){\n assert.sameValue(Object.getPrototypeOf(extension),Function.prototype);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),null);\n}\nvar baseMethodCalled;var staticMethodCalled;var overrideCalled;\nclass base{\n constructor(){};\n method(){baseMethodCalled=false;}\n static staticMethod(){staticMethodCalled=true;}\n override(){overrideCalled=\"fallback\"}\n}\nclass derived extends base{constructor(){super();};override(){overrideCalled=\"first\";}}\nvar derivedExpr=class extends base{constructor(){super();};override(){overrideCalled=\"first\";}};\nfor(let extension of [derived,derivedExpr]){\n baseMethodCalled=true;staticMethodCalled=false;overrideCalled=\"reset\";\n assert.sameValue(Object.getPrototypeOf(extension),base);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),base.prototype);\n (new extension()).method();\n assert.sameValue(baseMethodCalled,false);\n (new extension()).override();\n assert.sameValue(overrideCalled,\"first\");\n extension.staticMethod();\n assert.sameValue(staticMethodCalled,true);\n}\nfunction nope(){class Foo extends \"n\"{constructor(){}}}\nfunction nopeExpr(){(class extends \"e\"{constructor(){}});}\nassert.throws(TypeError,nope);assert.throws(TypeError,nopeExpr);\nnope=\"unset\";\nfunction stillNo(){class Foo extends nope{constructor(){}}}\nfunction stillNoExpr(){(class extends nope{constructor(){}});}\nassert.throws(TypeError,stillNo);assert.throws(TypeError,stillNoExpr);" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,()=>eval(`class a extends Math.cos {\nconstructor(){}}`));\nassert.throws(TypeError,()=>eval(\"(class a extends Math.sin{constructor(){}})\"));\nclass basic{constructor(){}}\nclass nullExtends extends null{constructor(){}}\nvar nullExtendsExpr=class extends null{constructor(){}};\nassert.sameValue(Object.getPrototypeOf(basic),Function.prototype);\nassert.sameValue(Object.getPrototypeOf(basic.prototype),Object.prototype);\nfor(let extension of [nullExtends,nullExtendsExpr]){\n assert.sameValue(Object.getPrototypeOf(extension),Function.prototype);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),null);\n}\nvar baseMethodCalled;var staticMethodCalled;var overrideCalled;\nclass base{\n constructor(){};\n method(){baseMethodCalled=false;}\n static staticMethod(){staticMethodCalled=true;}\n override(){overrideCalled=\"fallback\"}\n}\nclass derived extends base{constructor(){super();};override(){overrideCalled=\"first\";}}\nvar derivedExpr=class extends base{constructor(){super();};override(){overrideCalled=\"first\";}};\nfor(let extension of [derived,derivedExpr]){\n baseMethodCalled=true;staticMethodCalled=false;overrideCalled=\"reset\";\n assert.sameValue(Object.getPrototypeOf(extension),base);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),base.prototype);\n (new extension()).method();\n assert.sameValue(baseMethodCalled,false);\n (new extension()).override();\n assert.sameValue(overrideCalled,\"first\");\n extension.staticMethod();\n assert.sameValue(staticMethodCalled,true);\n}\nfunction nope(){class Foo extends \"n\"{constructor(){}}}\nfunction nopeExpr(){(class extends \"e\"{constructor(){}});}\nassert.throws(TypeError,nope);assert.throws(TypeError,nopeExpr);\nnope.prototype=\"unset\";\nfunction stillNo(){class Foo extends nope{constructor(){}}}\nfunction stillNoExpr(){(class extends nope{constructor(){}});}\nassert.throws(TypeError,stillNo);assert.throws(TypeError,stillNoExpr);" = some false := by kernel_rfl
example : inspect "assert.throws(TypeError,()=>eval(`class a extends Math.sin {\nconstructor(){}}`));\nassert.throws(TypeError,()=>eval(\"(class a extends Math.sin{constructor(){}})\"));\nclass basic{constructor(){}}\nclass nullExtends extends null{constructor(){}}\nvar nullExtendsExpr=class extends null{constructor(){}};\nassert.sameValue(Object.getPrototypeOf(basic),Function.prototype);\nassert.sameValue(Object.getPrototypeOf(basic.prototype),Object.prototype);\nfor(let extension of [nullExtends,nullExtendsExpr]){\n assert.sameValue(Object.getPrototypeOf(extension),Function.prototype);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),Object.prototype);\n}\nvar baseMethodCalled;var staticMethodCalled;var overrideCalled;\nclass base{\n constructor(){};\n method(){baseMethodCalled=false;}\n static staticMethod(){staticMethodCalled=true;}\n override(){overrideCalled=\"fallback\"}\n}\nclass derived extends base{constructor(){super();};override(){overrideCalled=\"first\";}}\nvar derivedExpr=class extends base{constructor(){super();};override(){overrideCalled=\"first\";}};\nfor(let extension of [derived,derivedExpr]){\n baseMethodCalled=true;staticMethodCalled=false;overrideCalled=\"reset\";\n assert.sameValue(Object.getPrototypeOf(extension),base);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),base.prototype);\n (new extension()).method();\n assert.sameValue(baseMethodCalled,false);\n (new extension()).override();\n assert.sameValue(overrideCalled,\"first\");\n extension.staticMethod();\n assert.sameValue(staticMethodCalled,true);\n}\nfunction nope(){class Foo extends \"n\"{constructor(){}}}\nfunction nopeExpr(){(class extends \"e\"{constructor(){}});}\nassert.throws(TypeError,nope);assert.throws(TypeError,nopeExpr);\nnope.prototype=\"unset\";\nfunction stillNo(){class Foo extends nope{constructor(){}}}\nfunction stillNoExpr(){(class extends nope{constructor(){}});}\nassert.throws(TypeError,stillNo);assert.throws(TypeError,stillNoExpr);" = some false := by kernel_rfl
example : inspect "assert.throws(TypeError,()=>eval(`class a extends Math.sin {\nconstructor(){}}`));\nassert.throws(TypeError,()=>eval(\"(class a extends Math.sin{constructor(){}})\"));\nclass basic{constructor(){}}\nclass nullExtends extends null{constructor(){}}\nvar nullExtendsExpr=class extends null{constructor(){}};\nassert.sameValue(Object.getPrototypeOf(basic),Function.prototype);\nassert.sameValue(Object.getPrototypeOf(basic.prototype),Object.prototype);\nfor(let extension of [nullExtends,nullExtendsExpr]){\n assert.sameValue(Object.getPrototypeOf(extension),Function.prototype);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),null);\n}\nvar baseMethodCalled;var staticMethodCalled;var overrideCalled;\nclass base{\n constructor(){};\n method(){baseMethodCalled=false;}\n static staticMethod(){staticMethodCalled=true;}\n override(){overrideCalled=\"fallback\"}\n}\nclass derived extends base{constructor(){super();};override(){overrideCalled=\"fallback\";}}\nvar derivedExpr=class extends base{constructor(){super();};override(){overrideCalled=\"fallback\";}};\nfor(let extension of [derived,derivedExpr]){\n baseMethodCalled=true;staticMethodCalled=false;overrideCalled=\"reset\";\n assert.sameValue(Object.getPrototypeOf(extension),base);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),base.prototype);\n (new extension()).method();\n assert.sameValue(baseMethodCalled,false);\n (new extension()).override();\n assert.sameValue(overrideCalled,\"first\");\n extension.staticMethod();\n assert.sameValue(staticMethodCalled,true);\n}\nfunction nope(){class Foo extends \"n\"{constructor(){}}}\nfunction nopeExpr(){(class extends \"e\"{constructor(){}});}\nassert.throws(TypeError,nope);assert.throws(TypeError,nopeExpr);\nnope.prototype=\"unset\";\nfunction stillNo(){class Foo extends nope{constructor(){}}}\nfunction stillNoExpr(){(class extends nope{constructor(){}});}\nassert.throws(TypeError,stillNo);assert.throws(TypeError,stillNoExpr);" = some false := by kernel_rfl
example : inspect "assert.throws(TypeError,()=>eval(`class a extends Math.sin {\nconstructor(){}}`));\nassert.throws(TypeError,()=>eval(\"(class a extends Math.sin{constructor(){}})\"));\nclass basic{constructor(){}}\nclass nullExtends extends null{constructor(){}}\nvar nullExtendsExpr=class extends null{constructor(){}};\nassert.sameValue(Object.getPrototypeOf(basic),Function.prototype);\nassert.sameValue(Object.getPrototypeOf(basic.prototype),Object.prototype);\nfor(let extension of [nullExtends,nullExtendsExpr]){\n assert.sameValue(Object.getPrototypeOf(extension),Function.prototype);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),null);\n}\nvar baseMethodCalled;var staticMethodCalled;var overrideCalled;\nclass base{\n constructor(){};\n method(){baseMethodCalled=false;}\n static staticMethod(){staticMethodCalled=true;}\n override(){overrideCalled=\"fallback\"}\n}\nclass derived extends base{constructor(){super();};override(){overrideCalled=\"first\";}}\nvar derivedExpr=class extends base{constructor(){super();};override(){overrideCalled=\"first\";}};\nfor(let extension of [derived,derivedExpr]){\n baseMethodCalled=true;staticMethodCalled=false;overrideCalled=\"reset\";\n assert.sameValue(Object.getPrototypeOf(extension),base);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),base.prototype);\n (new extension()).method();\n assert.sameValue(baseMethodCalled,true);\n (new extension()).override();\n assert.sameValue(overrideCalled,\"first\");\n extension.staticMethod();\n assert.sameValue(staticMethodCalled,true);\n}\nfunction nope(){class Foo extends \"n\"{constructor(){}}}\nfunction nopeExpr(){(class extends \"e\"{constructor(){}});}\nassert.throws(TypeError,nope);assert.throws(TypeError,nopeExpr);\nnope.prototype=\"unset\";\nfunction stillNo(){class Foo extends nope{constructor(){}}}\nfunction stillNoExpr(){(class extends nope{constructor(){}});}\nassert.throws(TypeError,stillNo);assert.throws(TypeError,stillNoExpr);" = some false := by kernel_rfl
example : inspect "assert.throws(TypeError,()=>eval(`class a extends Math.sin {\nconstructor(){}}`));\nassert.throws(TypeError,()=>eval(\"(class a extends Math.sin{constructor(){}})\"));\nclass basic{constructor(){}}\nclass nullExtends extends null{constructor(){}}\nvar nullExtendsExpr=class extends null{constructor(){}};\nassert.sameValue(Object.getPrototypeOf(basic),Function.prototype);\nassert.sameValue(Object.getPrototypeOf(basic.prototype),Object.prototype);\nfor(let extension of [nullExtends,nullExtendsExpr]){\n assert.sameValue(Object.getPrototypeOf(extension),Function.prototype);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),null);\n}\nvar baseMethodCalled;var staticMethodCalled;var overrideCalled;\nclass base{\n constructor(){};\n method(){baseMethodCalled=false;}\n static staticMethod(){staticMethodCalled=true;}\n override(){overrideCalled=\"fallback\"}\n}\nclass derived extends base{constructor(){super();};override(){overrideCalled=\"first\";}}\nvar derivedExpr=class extends base{constructor(){super();};override(){overrideCalled=\"first\";}};\nfor(let extension of [derived,derivedExpr]){\n baseMethodCalled=true;staticMethodCalled=false;overrideCalled=\"reset\";\n assert.sameValue(Object.getPrototypeOf(extension),base);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),base.prototype);\n (new extension()).method();\n assert.sameValue(baseMethodCalled,false);\n (new extension()).override();\n assert.sameValue(overrideCalled,\"first\");\n extension.staticMethod();\n assert.sameValue(staticMethodCalled,false);\n}\nfunction nope(){class Foo extends \"n\"{constructor(){}}}\nfunction nopeExpr(){(class extends \"e\"{constructor(){}});}\nassert.throws(TypeError,nope);assert.throws(TypeError,nopeExpr);\nnope.prototype=\"unset\";\nfunction stillNo(){class Foo extends nope{constructor(){}}}\nfunction stillNoExpr(){(class extends nope{constructor(){}});}\nassert.throws(TypeError,stillNo);assert.throws(TypeError,stillNoExpr);" = some false := by kernel_rfl
example : inspect "assert.throws(TypeError,()=>eval(`class a extends Math.sin {\nconstructor(){}}`));\nassert.throws(TypeError,()=>eval(\"(class a extends Math.sin{constructor(){}})\"));\nclass basic{constructor(){}}\nclass nullExtends extends null{constructor(){}}\nvar nullExtendsExpr=class extends null{constructor(){}};\nassert.sameValue(Object.getPrototypeOf(basic),Function.prototype);\nassert.sameValue(Object.getPrototypeOf(basic.prototype),Object.prototype);\nfor(let extension of [nullExtends,nullExtendsExpr]){\n assert.sameValue(Object.getPrototypeOf(extension),Function.prototype);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),null);\n}\nvar baseMethodCalled;var staticMethodCalled;var overrideCalled;\nclass base{\n constructor(){};\n method(){baseMethodCalled=false;}\n static staticMethod(){staticMethodCalled=true;}\n override(){overrideCalled=\"fallback\"}\n}\nclass derived extends base{constructor(){};override(){overrideCalled=\"first\";}}\nvar derivedExpr=class extends base{constructor(){super();};override(){overrideCalled=\"first\";}};\nfor(let extension of [derived,derivedExpr]){\n baseMethodCalled=true;staticMethodCalled=false;overrideCalled=\"reset\";\n assert.sameValue(Object.getPrototypeOf(extension),base);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),base.prototype);\n (new extension()).method();\n assert.sameValue(baseMethodCalled,false);\n (new extension()).override();\n assert.sameValue(overrideCalled,\"first\");\n extension.staticMethod();\n assert.sameValue(staticMethodCalled,true);\n}\nfunction nope(){class Foo extends \"n\"{constructor(){}}}\nfunction nopeExpr(){(class extends \"e\"{constructor(){}});}\nassert.throws(TypeError,nope);assert.throws(TypeError,nopeExpr);\nnope.prototype=\"unset\";\nfunction stillNo(){class Foo extends nope{constructor(){}}}\nfunction stillNoExpr(){(class extends nope{constructor(){}});}\nassert.throws(TypeError,stillNo);assert.throws(TypeError,stillNoExpr);" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,()\n=>eval(`class a extends Math.sin {\nconstructor(){}}`));\nassert.throws(TypeError,()=>eval(\"(class a extends Math.sin{constructor(){}})\"));\nclass basic{constructor(){}}\nclass nullExtends extends null{constructor(){}}\nvar nullExtendsExpr=class extends null{constructor(){}};\nassert.sameValue(Object.getPrototypeOf(basic),Function.prototype);\nassert.sameValue(Object.getPrototypeOf(basic.prototype),Object.prototype);\nfor(let extension of [nullExtends,nullExtendsExpr]){\n assert.sameValue(Object.getPrototypeOf(extension),Function.prototype);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),null);\n}\nvar baseMethodCalled;var staticMethodCalled;var overrideCalled;\nclass base{\n constructor(){};\n method(){baseMethodCalled=false;}\n static staticMethod(){staticMethodCalled=true;}\n override(){overrideCalled=\"fallback\"}\n}\nclass derived extends base{constructor(){super();};override(){overrideCalled=\"first\";}}\nvar derivedExpr=class extends base{constructor(){super();};override(){overrideCalled=\"first\";}};\nfor(let extension of [derived,derivedExpr]){\n baseMethodCalled=true;staticMethodCalled=false;overrideCalled=\"reset\";\n assert.sameValue(Object.getPrototypeOf(extension),base);\n assert.sameValue(Object.getPrototypeOf(extension.prototype),base.prototype);\n (new extension()).method();\n assert.sameValue(baseMethodCalled,false);\n (new extension()).override();\n assert.sameValue(overrideCalled,\"first\");\n extension.staticMethod();\n assert.sameValue(staticMethodCalled,true);\n}\nfunction nope(){class Foo extends \"n\"{constructor(){}}}\nfunction nopeExpr(){(class extends \"e\"{constructor(){}});}\nassert.throws(TypeError,nope);assert.throws(TypeError,nopeExpr);\nnope.prototype=\"unset\";\nfunction stillNo(){class Foo extends nope{constructor(){}}}\nfunction stillNoExpr(){(class extends nope{constructor(){}});}\nassert.throws(TypeError,stillNo);assert.throws(TypeError,stillNoExpr);" = none := by kernel_rfl

end JsProof.Test262.SmClassHeritage.Tests

#print axioms JsProof.Test262.SmClassHeritage.piece
#print axioms JsProof.Test262.SmClassHeritage.scheme
#print axioms JsProof.Test262.SmClassHeritage.lex
#print axioms JsProof.Test262.SmClassHeritage.Parent
#print axioms JsProof.Test262.SmClassHeritage.Pair
#print axioms JsProof.Test262.SmClassHeritage.Flags
#print axioms JsProof.Test262.SmClassHeritage.Program
#print axioms JsProof.Test262.SmClassHeritage.ctor
#print axioms JsProof.Test262.SmClassHeritage.prototype
#print axioms JsProof.Test262.SmClassHeritage.evalTrial
#print axioms JsProof.Test262.SmClassHeritage.inner
#print axioms JsProof.Test262.SmClassHeritage.accepted
#print axioms JsProof.Test262.SmClassHeritage.Parsed
#print axioms JsProof.Test262.SmClassHeritage.accepted_iff
#print axioms JsProof.Test262.SmClassHeritage.parent
#print axioms JsProof.Test262.SmClassHeritage.query
#print axioms JsProof.Test262.SmClassHeritage.queries
#print axioms JsProof.Test262.SmClassHeritage.forPair
#print axioms JsProof.Test262.SmClassHeritage.overrides
#print axioms JsProof.Test262.SmClassHeritage.baseBody
#print axioms JsProof.Test262.SmClassHeritage.derivedBody
#print axioms JsProof.Test262.SmClassHeritage.clearFlags
#print axioms JsProof.Test262.SmClassHeritage.checkMethod
#print axioms JsProof.Test262.SmClassHeritage.checks
#print axioms JsProof.Test262.SmClassHeritage.rejectHead
#print axioms JsProof.Test262.SmClassHeritage.rejectEnd
#print axioms JsProof.Test262.SmClassHeritage.raised
#print axioms JsProof.Test262.SmClassHeritage.parse
#print axioms JsProof.Test262.SmClassHeritage.global
#print axioms JsProof.Test262.SmClassHeritage.mathId
#print axioms JsProof.Test262.SmClassHeritage.sinId
#print axioms JsProof.Test262.SmClassHeritage.nope
#print axioms JsProof.Test262.SmClassHeritage.scope
#print axioms JsProof.Test262.SmClassHeritage.math
#print axioms JsProof.Test262.SmClassHeritage.prelude
#print axioms JsProof.Test262.SmClassHeritage.initial
#print axioms JsProof.Test262.SmClassHeritage.gate
#print axioms JsProof.Test262.SmClassHeritage.Sine
#print axioms JsProof.Test262.SmClassHeritage.invalidSin
#print axioms JsProof.Test262.SmClassHeritage.noParent
#print axioms JsProof.Test262.SmClassHeritage.nullSelected
#print axioms JsProof.Test262.SmClassHeritage.primitive
#print axioms JsProof.Test262.SmClassHeritage.assign
#print axioms JsProof.Test262.SmClassHeritage.assign_iff
#print axioms JsProof.Test262.SmClassHeritage.poison
#print axioms JsProof.Test262.SmClassHeritage.Poisoned
#print axioms JsProof.Test262.SmClassHeritage.poison_iff
#print axioms JsProof.Test262.SmClassHeritage.Poisoned.reject
#print axioms JsProof.Test262.SmClassHeritage.parentValue
#print axioms JsProof.Test262.SmClassHeritage.checkLink
#print axioms JsProof.Test262.SmClassHeritage.Link
#print axioms JsProof.Test262.SmClassHeritage.checkLink_iff
#print axioms JsProof.Test262.SmClassHeritage.Link.observed
#print axioms JsProof.Test262.SmClassHeritage.measure
#print axioms JsProof.Test262.SmClassHeritage.Measured
#print axioms JsProof.Test262.SmClassHeritage.measure_iff
#print axioms JsProof.Test262.SmClassHeritage.plain
#print axioms JsProof.Test262.SmClassHeritage.declared
#print axioms JsProof.Test262.SmClassHeritage.examples
#print axioms JsProof.Test262.SmClassHeritage.basic
#print axioms JsProof.Test262.SmClassHeritage.classes
#print axioms JsProof.Test262.SmClassHeritage.nullCases
#print axioms JsProof.Test262.SmClassHeritage.NullCases
#print axioms JsProof.Test262.SmClassHeritage.nullCases_iff
#print axioms JsProof.Test262.SmClassHeritage.ScriptMethod
#print axioms JsProof.Test262.SmClassHeritage.methods
#print axioms JsProof.Test262.SmClassHeritage.replacement
#print axioms JsProof.Test262.SmClassHeritage.entry
#print axioms JsProof.Test262.SmClassHeritage.Closure
#print axioms JsProof.Test262.SmClassHeritage.State
#print axioms JsProof.Test262.SmClassHeritage.add
#print axioms JsProof.Test262.SmClassHeritage.Added
#print axioms JsProof.Test262.SmClassHeritage.add_iff
#print axioms JsProof.Test262.SmClassHeritage.populate
#print axioms JsProof.Test262.SmClassHeritage.Populated
#print axioms JsProof.Test262.SmClassHeritage.populate_iff
#print axioms JsProof.Test262.SmClassHeritage.makeChild
#print axioms JsProof.Test262.SmClassHeritage.Child
#print axioms JsProof.Test262.SmClassHeritage.child_iff
#print axioms JsProof.Test262.SmClassHeritage.Child.links
#print axioms JsProof.Test262.SmClassHeritage.construct
#print axioms JsProof.Test262.SmClassHeritage.Constructed
#print axioms JsProof.Test262.SmClassHeritage.construct_iff
#print axioms JsProof.Test262.SmClassHeritage.Constructed.receiver
#print axioms JsProof.Test262.SmClassHeritage.resolve
#print axioms JsProof.Test262.SmClassHeritage.registered
#print axioms JsProof.Test262.SmClassHeritage.effect
#print axioms JsProof.Test262.SmClassHeritage.ops
#print axioms JsProof.Test262.SmClassHeritage.Request
#print axioms JsProof.Test262.SmClassHeritage.call
#print axioms JsProof.Test262.SmClassHeritage.Called
#print axioms JsProof.Test262.SmClassHeritage.call_iff
#print axioms JsProof.Test262.SmClassHeritage.Called.dispatch
#print axioms JsProof.Test262.SmClassHeritage.inspect
#print axioms JsProof.Test262.SmClassHeritage.Inspected
#print axioms JsProof.Test262.SmClassHeritage.inspect_iff
#print axioms JsProof.Test262.SmClassHeritage.clear
#print axioms JsProof.Test262.SmClassHeritage.Cleared
#print axioms JsProof.Test262.SmClassHeritage.clear_iff
#print axioms JsProof.Test262.SmClassHeritage.inherited
#print axioms JsProof.Test262.SmClassHeritage.overrideTest
#print axioms JsProof.Test262.SmClassHeritage.staticTest
#print axioms JsProof.Test262.SmClassHeritage.body
#print axioms JsProof.Test262.SmClassHeritage.Round
#print axioms JsProof.Test262.SmClassHeritage.round_iff
#print axioms JsProof.Test262.SmClassHeritage.Constructed.size
#print axioms JsProof.Test262.SmClassHeritage.Called.size
#print axioms JsProof.Test262.SmClassHeritage.Round.receivers
#print axioms JsProof.Test262.SmClassHeritage.begin
#print axioms JsProof.Test262.SmClassHeritage.run
#print axioms JsProof.Test262.SmClassHeritage.Executed
#print axioms JsProof.Test262.SmClassHeritage.run_iff
#print axioms JsProof.Test262.SmClassHeritage.Child.fresh
#print axioms JsProof.Test262.SmClassHeritage.Executed.both
#print axioms JsProof.Test262.SmClassHeritage.approved
#print axioms JsProof.Test262.SmClassHeritage.Runs
#print axioms JsProof.Test262.SmClassHeritage.approved_iff
#print axioms JsProof.Test262.SmClassHeritage.Pass
#print axioms JsProof.Test262.SmClassHeritage.verified
#print axioms JsProof.Test262.SmClassHeritage.Pass.replay
#print axioms JsProof.Test262.SmClassHeritage.Pass.observed
