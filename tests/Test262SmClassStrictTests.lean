import Test262SmClassStrict
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassStrict.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : Objects.Assignment.run (assignment false true (GeneratorMeta.num 3)) start =
    some (.normal (GeneratorMeta.num 3),locked start) := by kernel_rfl
example : Objects.Assignment.run (assignment false false (GeneratorMeta.num 3)) start =
    some (.typeError,start) := by kernel_rfl

example : inspect "class a{constructor(){Object.preventExtensions({}).prop=7;}}\nassert.throws(TypeError,()=>new a());\nvar aExpr=class{constructor(){Object.preventExtensions().prop=8;}};\nassert.throws(TypeError,()=>new aExpr());\nfunction shouldThrowCPN(){class b{[Object.preventExtensions({}).prop=9](){}constructor(){}}}\nfunction shouldThrowCPNExpr(){var b=class{[Object.preventExtensions({}).prop=10](){}constructor(){}};}\nassert.throws(TypeError,shouldThrowCPN);assert.throws(TypeError,shouldThrowCPNExpr);\nfunction shouldThrowHeritage(){class b extends(Object.preventExtensions({}).prop=11){constructor(){}}}\nfunction shouldThrowHeritageExpr(){var b=class extends(Object.preventExtensions({}).prop=12){constructor(){}};}\nassert.throws(TypeError,shouldThrowHeritage);assert.throws(TypeError,shouldThrowHeritageExpr);" = some true := by kernel_rfl
example : inspect "class a{constructor(){Object.preventExtensions({}).prop=7;}}\nassert.throws(ReferenceError,()=>new a());\nvar aExpr=class{constructor(){Object.preventExtensions().prop=8;}};\nassert.throws(TypeError,()=>new aExpr());\nfunction shouldThrowCPN(){class b{[Object.preventExtensions({}).prop=9](){}constructor(){}}}\nfunction shouldThrowCPNExpr(){var b=class{[Object.preventExtensions({}).prop=10](){}constructor(){}};}\nassert.throws(TypeError,shouldThrowCPN);assert.throws(TypeError,shouldThrowCPNExpr);\nfunction shouldThrowHeritage(){class b extends(Object.preventExtensions({}).prop=11){constructor(){}}}\nfunction shouldThrowHeritageExpr(){var b=class extends(Object.preventExtensions({}).prop=12){constructor(){}};}\nassert.throws(TypeError,shouldThrowHeritage);assert.throws(TypeError,shouldThrowHeritageExpr);" = none := by kernel_rfl
example : inspect "class a{constructor(){Object.preventExtensions({}).prop=7;}}\nassert.throws(TypeError,()\n=>new a());\nvar aExpr=class{constructor(){Object.preventExtensions().prop=8;}};\nassert.throws(TypeError,()=>new aExpr());\nfunction shouldThrowCPN(){class b{[Object.preventExtensions({}).prop=9](){}constructor(){}}}\nfunction shouldThrowCPNExpr(){var b=class{[Object.preventExtensions({}).prop=10](){}constructor(){}};}\nassert.throws(TypeError,shouldThrowCPN);assert.throws(TypeError,shouldThrowCPNExpr);\nfunction shouldThrowHeritage(){class b extends(Object.preventExtensions({}).prop=11){constructor(){}}}\nfunction shouldThrowHeritageExpr(){var b=class extends(Object.preventExtensions({}).prop=12){constructor(){}};}\nassert.throws(TypeError,shouldThrowHeritage);assert.throws(TypeError,shouldThrowHeritageExpr);" = none := by kernel_rfl
example : inspect "class a{constructor(){Object.preventExtensions({}).prop=7;}}\nassert.throws(TypeError,()=>new a());\nvar aExpr=class{constructor(){Object.preventExtensions({}).prop=8;}};\nassert.throws(TypeError,()=>new aExpr());\nfunction shouldThrowCPN(){class b{[Object.preventExtensions({}).prop=9](){}constructor(){}}}\nfunction shouldThrowCPNExpr(){var b=class{[Object.preventExtensions({}).prop=10](){}constructor(){}};}\nassert.throws(TypeError,shouldThrowCPN);assert.throws(TypeError,shouldThrowCPNExpr);\nfunction shouldThrowHeritage(){class b extends(Object.preventExtensions({}).prop=11){constructor(){}}}\nfunction shouldThrowHeritageExpr(){var b=class extends(Object.preventExtensions({}).prop=12){constructor(){}};}\nassert.throws(TypeError,shouldThrowHeritage);assert.throws(TypeError,shouldThrowHeritageExpr);" = none := by kernel_rfl
example : inspect "class a{constructor(){Object.preventExtensions({}).prop=7;}}\nassert.throws(TypeError,()=>new a());\nvar aExpr=class{constructor(){Object.preventExtensions().prop=8;}};\nassert.throws(TypeError,()=>new aExpr());\nfunction shouldThrowCPN(){class b{[Object.preventExtensions({}).prop+=9](){}constructor(){}}}\nfunction shouldThrowCPNExpr(){var b=class{[Object.preventExtensions({}).prop=10](){}constructor(){}};}\nassert.throws(TypeError,shouldThrowCPN);assert.throws(TypeError,shouldThrowCPNExpr);\nfunction shouldThrowHeritage(){class b extends(Object.preventExtensions({}).prop=11){constructor(){}}}\nfunction shouldThrowHeritageExpr(){var b=class extends(Object.preventExtensions({}).prop=12){constructor(){}};}\nassert.throws(TypeError,shouldThrowHeritage);assert.throws(TypeError,shouldThrowHeritageExpr);" = none := by kernel_rfl
example : inspect "class a{constructor(){Object.preventExtensions({}).prop=7;}}\nassert.throws(TypeError,()=>new a());\nvar aExpr=class{constructor(){Object.preventExtensions().prop=8;}};\nassert.throws(TypeError,()=>new aExpr());\nfunction shouldThrowCPN(){class b{[Object.preventExtensions({}).prop=9](){}constructor(){}}}\nfunction shouldThrowCPNExpr(){var b=class{[Object.preventExtensions({}).prop=10](){}constructor(){}};}\nassert.throws(TypeError,shouldThrowCPNExpr);assert.throws(TypeError,shouldThrowCPNExpr);\nfunction shouldThrowHeritage(){class b extends(Object.preventExtensions({}).prop=11){constructor(){}}}\nfunction shouldThrowHeritageExpr(){var b=class extends(Object.preventExtensions({}).prop=12){constructor(){}};}\nassert.throws(TypeError,shouldThrowHeritage);assert.throws(TypeError,shouldThrowHeritageExpr);" = none := by kernel_rfl
example : inspect "class a{constructor(){Object.preventExtensions({}).prop=7;}}\nassert.throws(TypeError,()=>new a());\nvar aExpr=class{constructor(){Object.preventExtensions().prop=8;}};\nassert.throws(TypeError,()=>new aExpr());\nfunction shouldThrowCPN(){class b{[Object.preventExtensions({}).prop=9](){}constructor(){}}}\nfunction shouldThrowCPNExpr(){var b=class{[Object.preventExtensions({}).prop=10](){}constructor(){}};}\nassert.throws(TypeError,shouldThrowCPN);assert.throws(TypeError,shouldThrowCPNExpr);\nfunction shouldThrowHeritage(){class b extendsObject.preventExtensions({}).prop=11{constructor(){}}}\nfunction shouldThrowHeritageExpr(){var b=class extends(Object.preventExtensions({}).prop=12){constructor(){}};}\nassert.throws(TypeError,shouldThrowHeritage);assert.throws(TypeError,shouldThrowHeritageExpr);" = none := by kernel_rfl
example : inspect "class a{constructor(){Object.preventExtensions({}).prop=7;}}\nassert.throws(TypeError,()=>new a());\nvar aExpr=class{constructor(){Object.preventExtensions().prop=8;}};\nassert.throws(TypeError,()=>new aExpr());\nfunction shouldThrowCPN(){class b{[Object.preventExtensions({}).prop=9](){}constructor(){}}}\nfunction shouldThrowCPNExpr(){var b=class{[Object.preventExtensions({}).prop=10](){}constructor(){}};}\nassert.throws(TypeError,shouldThrowCPN);assert.throws(TypeError,shouldThrowCPNExpr);\nfunction shouldThrowHeritage(){class b extends(Object.preventExtensions({}).prop=11){constructor(){}}}\nfunction shouldThrowHeritageExpr(){var b=class extends(Object.preventExtensions({}).prop=12){constructor(){}};}\nassert.throws(TypeError,shouldThrowHeritage);assert.throws(TypeError,shouldThrowHeritageExpr);;" = none := by kernel_rfl

end JsProof.Test262.SmClassStrict.Tests

#print axioms JsProof.Test262.SmClassStrict.piece
#print axioms JsProof.Test262.SmClassStrict.scheme
#print axioms JsProof.Test262.SmClassStrict.lex
#print axioms JsProof.Test262.SmClassStrict.Program
#print axioms JsProof.Test262.SmClassStrict.Site
#print axioms JsProof.Test262.SmClassStrict.Attempt
#print axioms JsProof.Test262.SmClassStrict.schedule
#print axioms JsProof.Test262.SmClassStrict.write
#print axioms JsProof.Test262.SmClassStrict.ctor
#print axioms JsProof.Test262.SmClassStrict.enter
#print axioms JsProof.Test262.SmClassStrict.tailClass
#print axioms JsProof.Test262.SmClassStrict.construction
#print axioms JsProof.Test262.SmClassStrict.callback
#print axioms JsProof.Test262.SmClassStrict.wrapper
#print axioms JsProof.Test262.SmClassStrict.check
#print axioms JsProof.Test262.SmClassStrict.pair
#print axioms JsProof.Test262.SmClassStrict.parse
#print axioms JsProof.Test262.SmClassStrict.ctorObject
#print axioms JsProof.Test262.SmClassStrict.start
#print axioms JsProof.Test262.SmClassStrict.Ready
#print axioms JsProof.Test262.SmClassStrict.initial
#print axioms JsProof.Test262.SmClassStrict.Keeps
#print axioms JsProof.Test262.SmClassStrict.Ready.kept
#print axioms JsProof.Test262.SmClassStrict.Ready.fresh
#print axioms JsProof.Test262.SmClassStrict.Ready.method
#print axioms JsProof.Test262.SmClassStrict.literal
#print axioms JsProof.Test262.SmClassStrict.locked
#print axioms JsProof.Test262.SmClassStrict.locked_preserves
#print axioms JsProof.Test262.SmClassStrict.locked_node
#print axioms JsProof.Test262.SmClassStrict.prevent
#print axioms JsProof.Test262.SmClassStrict.with_object
#print axioms JsProof.Test262.SmClassStrict.no_object
#print axioms JsProof.Test262.SmClassStrict.assignment
#print axioms JsProof.Test262.SmClassStrict.blocked
#print axioms JsProof.Test262.SmClassStrict.strict_write
#print axioms JsProof.Test262.SmClassStrict.sloppy_write
#print axioms JsProof.Test262.SmClassStrict.missing_write
#print axioms JsProof.Test262.SmClassStrict.Attempt.title
#print axioms JsProof.Test262.SmClassStrict.Attempt.pair
#print axioms JsProof.Test262.SmClassStrict.Attempt.thisObject
#print axioms JsProof.Test262.SmClassStrict.Attempt.entry
#print axioms JsProof.Test262.SmClassStrict.Attempt.output
#print axioms JsProof.Test262.SmClassStrict.Attempt.body
#print axioms JsProof.Test262.SmClassStrict.Attempt.run
#print axioms JsProof.Test262.SmClassStrict.Attempt.fresh
#print axioms JsProof.Test262.SmClassStrict.Attempt.ready
#print axioms JsProof.Test262.SmClassStrict.Attempt.ready_output
#print axioms JsProof.Test262.SmClassStrict.Attempt.denied
#print axioms JsProof.Test262.SmClassStrict.Attempt.Creation
#print axioms JsProof.Test262.SmClassStrict.Attempt.constructed
#print axioms JsProof.Test262.SmClassStrict.Attempt.fails
#print axioms JsProof.Test262.SmClassStrict.Failed
#print axioms JsProof.Test262.SmClassStrict.failed
#print axioms JsProof.Test262.SmClassStrict.execute
#print axioms JsProof.Test262.SmClassStrict.Trace
#print axioms JsProof.Test262.SmClassStrict.Trace.done
#print axioms JsProof.Test262.SmClassStrict.total
#print axioms JsProof.Test262.SmClassStrict.execute_iff
#print axioms JsProof.Test262.SmClassStrict.approved
#print axioms JsProof.Test262.SmClassStrict.Runs
#print axioms JsProof.Test262.SmClassStrict.admitted
#print axioms JsProof.Test262.SmClassStrict.approved_iff
#print axioms JsProof.Test262.SmClassStrict.Pass
#print axioms JsProof.Test262.SmClassStrict.verified
#print axioms JsProof.Test262.SmClassStrict.Pass.replay
