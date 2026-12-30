import Test262IdentifierWalk
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.IdentifierWalk.Tests

open JsProof.Values


def inspect (mode : Option Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect none "var x=9;function f1(){ function f2(){return x;};return f2();}if(!(f1()===9)){throw new Test262Error(\"wrong\");}" = some true := by kernel_rfl
example : inspect none "var x=9;function f1(){var x=3; function f2(){return x;};return f2();}if(!(f1()===3)){throw new Test262Error(\"wrong\");}" = some true := by kernel_rfl
example : inspect none "var x=9;function f1(){ function f2(){return x;};var x=3;return f2();}if(!(f1()===3)){throw new Test262Error(\"wrong\");}" = some true := by kernel_rfl
example : inspect none "var x=9;function f1(){ function f2(){return x;};return f2();var x=3;}if(!(f1()===undefined)){throw new Test262Error(\"wrong\");}" = some true := by kernel_rfl
example : inspect (some false) "var x=9;var myObj={x:\"near\"};function f1(){ function f2(){with(myObj){return x;}};return f2();}if(!(f1()===\"near\")){throw new Test262Error(\"wrong\");}" = some true := by kernel_rfl
example : inspect (some false) "var x=9;var myObj={x:\"near\"};function f1(){var x=3; function f2(){with(myObj){return x;}};return f2();}if(!(f1()===\"near\")){throw new Test262Error(\"wrong\");}" = some true := by kernel_rfl
example : inspect (some false) "var x=9;var myObj={x:\"near\"};function f1(){ function f2(){with(myObj){return x;}};var x=3;return f2();}if(!(f1()===\"near\")){throw new Test262Error(\"wrong\");}" = some true := by kernel_rfl
example : inspect (some false) "var x=9;var myObj={x:\"near\"};function f1(){ function f2(){with(myObj){return x;}};return f2();var x=3;}if(!(f1()===\"near\")){throw new Test262Error(\"wrong\");}" = some true := by kernel_rfl
example : inspect (some false) "var x=9;var myObj={x:\"near\"};function f1(){with(myObj){return x;}}if(!(f1()===\"near\")){throw new Test262Error(\"wrong\");}" = some true := by kernel_rfl
example : inspect none "var x=18; this[Symbol.unscopables]={x:true};assert.sameValue(x,18);" = some true := by kernel_rfl
example : inspect none "var x=18; this[Symbol.unscopables]={x:true};assert.sameValue(x,42);" = some false := by kernel_rfl
example : inspect (some false) "var x=18; this[Symbol.unscopables]={x:true};assert.sameValue(x,18);" = some false := by kernel_rfl
example : inspect none "var x=9;function f1(){ function f2(){return x;};return f2();var x=3;}if(!(f1()===9)){throw new Test262Error(\"wrong\");}" = some false := by kernel_rfl
example : inspect none "var x=9;function f1(){ function f2(){return x;};return f2();var x=3;}if(!(f1()===3)){throw new Test262Error(\"wrong\");}" = some false := by kernel_rfl
example : inspect none "var x=9;function f1(){var x=3; function f2(){return x;};var x=3;return f2();}if(!(f1()===3)){throw new Test262Error(\"wrong\");}" = none := by kernel_rfl
example : inspect none "var x=9;function f1(){var x=3; function f2(){return\nx;};return f2();}if(!(f1()===3)){throw new Test262Error(\"wrong\");}" = none := by kernel_rfl
example : inspect none "var x=9;function f1(){var x=3; function f2(){return/*\n*/x;};return f2();}if(!(f1()===3)){throw new Test262Error(\"wrong\");}" = none := by kernel_rfl
example : inspect none "var x=9;var myObj={x:\"near\"};function f1(){ function f2(){with(myObj){return x;}};return f2();var x=3;}if(!(f1()===\"near\")){throw new Test262Error(\"wrong\");}" = some false := by kernel_rfl
example : inspect (some true) "var x=9;var myObj={x:\"near\"};function f1(){ function f2(){with(myObj){return x;}};return f2();var x=3;}if(!(f1()===\"near\")){throw new Test262Error(\"wrong\");}" = some false := by kernel_rfl
example : inspect (some false) "var x=9;var myObj={x:\"near\"};function f1(){var x=3; function f2(){with(myObj){return x;}};return f2();}if(!(f1()===3)){throw new Test262Error(\"wrong\");}" = some false := by kernel_rfl
example : inspect (some false) "var x=9;var myObj={x:\"near\"};function f1(){ function f2(){return x;};return f2();}if(!(f1()===9)){throw new Test262Error(\"wrong\");}" = none := by kernel_rfl
example : inspect none "var x=9;function f1(){ function f2(){return x;};return f2();}if(!(f1()===9)){throw\nnew Test262Error(\"wrong\");}" = none := by kernel_rfl
example : inspect none "var x=18; this[Symbol.unscopables]={x:true};assert.sameValue(x,18);x++;" = none := by kernel_rfl

end JsProof.Test262.IdentifierWalk.Tests

#print axioms JsProof.Test262.IdentifierWalk.Store
#print axioms JsProof.Test262.IdentifierWalk.blank
#print axioms JsProof.Test262.IdentifierWalk.x
#print axioms JsProof.Test262.IdentifierWalk.f
#print axioms JsProof.Test262.IdentifierWalk.obj
#print axioms JsProof.Test262.IdentifierWalk.txt
#print axioms JsProof.Test262.IdentifierWalk.root
#print axioms JsProof.Test262.IdentifierWalk.child
#print axioms JsProof.Test262.IdentifierWalk.mask
#print axioms JsProof.Test262.IdentifierWalk.outer
#print axioms JsProof.Test262.IdentifierWalk.fnSlot
#print axioms JsProof.Test262.IdentifierWalk.global
#print axioms JsProof.Test262.IdentifierWalk.my
#print axioms JsProof.Test262.IdentifierWalk.self
#print axioms JsProof.Test262.IdentifierWalk.prepared
#print axioms JsProof.Test262.IdentifierWalk.base
#print axioms JsProof.Test262.IdentifierWalk.context
#print axioms JsProof.Test262.IdentifierWalk.lookup
#print axioms JsProof.Test262.IdentifierWalk.Top
#print axioms JsProof.Test262.IdentifierWalk.top
#print axioms JsProof.Test262.IdentifierWalk.ordinary
#print axioms JsProof.Test262.IdentifierWalk.unready
#print axioms JsProof.Test262.IdentifierWalk.literal
#print axioms JsProof.Test262.IdentifierWalk.installed
#print axioms JsProof.Test262.IdentifierWalk.heap
#print axioms JsProof.Test262.IdentifierWalk.Setup
#print axioms JsProof.Test262.IdentifierWalk.setup
#print axioms JsProof.Test262.IdentifierWalk.Body
#print axioms JsProof.Test262.IdentifierWalk.Body.nested
#print axioms JsProof.Test262.IdentifierWalk.Item
#print axioms JsProof.Test262.IdentifierWalk.Body.items
#print axioms JsProof.Test262.IdentifierWalk.hoisted
#print axioms JsProof.Test262.IdentifierWalk.Body.expected
#print axioms JsProof.Test262.IdentifierWalk.Body.owner
#print axioms JsProof.Test262.IdentifierWalk.localFrame
#print axioms JsProof.Test262.IdentifierWalk.parent
#print axioms JsProof.Test262.IdentifierWalk.activate
#print axioms JsProof.Test262.IdentifierWalk.Closure
#print axioms JsProof.Test262.IdentifierWalk.Entry
#print axioms JsProof.Test262.IdentifierWalk.enter
#print axioms JsProof.Test262.IdentifierWalk.Entry.assign
#print axioms JsProof.Test262.IdentifierWalk.atReturn
#print axioms JsProof.Test262.IdentifierWalk.reach
#print axioms JsProof.Test262.IdentifierWalk.ignores_tail
#print axioms JsProof.Test262.IdentifierWalk.env
#print axioms JsProof.Test262.IdentifierWalk.Resolved
#print axioms JsProof.Test262.IdentifierWalk.Entered
#print axioms JsProof.Test262.IdentifierWalk.entered
#print axioms JsProof.Test262.IdentifierWalk.unmasked
#print axioms JsProof.Test262.IdentifierWalk.nearer
#print axioms JsProof.Test262.IdentifierWalk.on
#print axioms JsProof.Test262.IdentifierWalk.field
#print axioms JsProof.Test262.IdentifierWalk.seeded
#print axioms JsProof.Test262.IdentifierWalk.allocated
#print axioms JsProof.Test262.IdentifierWalk.hidden
#print axioms JsProof.Test262.IdentifierWalk.Unscopables
#print axioms JsProof.Test262.IdentifierWalk.hidden_only_in_with
#print axioms JsProof.Test262.IdentifierWalk.Expected
#print axioms JsProof.Test262.IdentifierWalk.Expected.value
#print axioms JsProof.Test262.IdentifierWalk.Program
#print axioms JsProof.Test262.IdentifierWalk.equal
#print axioms JsProof.Test262.IdentifierWalk.approved
#print axioms JsProof.Test262.IdentifierWalk.required
#print axioms JsProof.Test262.IdentifierWalk.Returned
#print axioms JsProof.Test262.IdentifierWalk.returned
#print axioms JsProof.Test262.IdentifierWalk.intercepted
#print axioms JsProof.Test262.IdentifierWalk.Observed
#print axioms JsProof.Test262.IdentifierWalk.evaluated
#print axioms JsProof.Test262.IdentifierWalk.lex
#print axioms JsProof.Test262.IdentifierWalk.expectation
#print axioms JsProof.Test262.IdentifierWalk.withEntry
#print axioms JsProof.Test262.IdentifierWalk.readReturn
#print axioms JsProof.Test262.IdentifierWalk.nested
#print axioms JsProof.Test262.IdentifierWalk.objectLiteral
#print axioms JsProof.Test262.IdentifierWalk.closure
#print axioms JsProof.Test262.IdentifierWalk.symbol
#print axioms JsProof.Test262.IdentifierWalk.parse
#print axioms JsProof.Test262.IdentifierWalk.Pass
#print axioms JsProof.Test262.IdentifierWalk.verified
#print axioms JsProof.Test262.IdentifierWalk.Pass.replay
