import Test262ClassForwardArgs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ClassForwardArgs.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");super(7,5);}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,0,\"probe\");class Subclass2 extends Base {constructor(x,y){constructCounts.subclass2++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,8);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,3,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");" = some true := by kernel_rfl
example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");super(9,1);}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,0,\"probe\");class Subclass2 extends Base {constructor(x,y){constructCounts.subclass2++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,8);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,3,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");" = some false := by kernel_rfl
example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base++;assert.sameValue(arguments.length,0,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");super(7,5);}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,0,\"probe\");class Subclass2 extends Base {constructor(x,y){constructCounts.subclass2++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,8);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,3,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");" = some false := by kernel_rfl
example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");super(7,5);}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,0,\"probe\");class Subclass2 extends Base {constructor(x,y){constructCounts.subclass2++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,7);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,3,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");" = some false := by kernel_rfl
example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");super(7,5);}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,2,\"probe\");class Subclass2 extends Base {constructor(x,y){constructCounts.subclass2++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,8);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,3,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");" = some false := by kernel_rfl
example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");super(7,5);}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,0,\"probe\");class Subclass2 extends Base {constructor(x,y){constructCounts.subclass2++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,8);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,1,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");" = some false := by kernel_rfl
example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");super(7,5);}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,0,\"probe\");class Subclass2 extends Base {constructor(x,y){constructCounts.base++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,8);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,3,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");" = none := by kernel_rfl
example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base\n++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");super(7,5);}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,0,\"probe\");class Subclass2 extends Base {constructor(x,y){constructCounts.subclass2++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,8);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,3,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");" = none := by kernel_rfl
example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");super(7,5);}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,0,\"probe\");class Subclass2 extends Base {constructor(x,x){constructCounts.subclass2++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,8);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,3,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");" = none := by kernel_rfl
example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,0,\"probe\");class Subclass2 extends Base {constructor(x,y){constructCounts.subclass2++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,8);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,3,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");" = none := by kernel_rfl
example : inspect "var constructCounts={base:0,subclass:0,subclass2:0};class Base {constructor(){constructCounts.base++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],7,\"probe\");assert.sameValue(arguments[1],5,\"probe\");}}var b=new Base(7,5);class Subclass extends Base {constructor(){constructCounts.subclass++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],9,\"probe\");assert.sameValue(arguments[1],1,\"probe\");super(7,5);}}var s=new Subclass(9,1);assert.sameValue(Subclass.length,0,\"probe\");class Subclass2 extends Base {constructor(x,y){constructCounts.subclass2++;assert.sameValue(arguments.length,2,\"probe\");assert.sameValue(arguments[0],0,\"probe\");assert.sameValue(arguments[1],8,\"probe\");super(7,5);}}var s2=new Subclass2(0,8);assert.sameValue(Subclass2.length,2,\"probe\");assert.sameValue(constructCounts.base,3,\"probe\");assert.sameValue(constructCounts.subclass,1,\"probe\");assert.sameValue(constructCounts.subclass2,1,\"probe\");void 0;" = none := by kernel_rfl

end JsProof.Test262.ClassForwardArgs.Tests

#print axioms JsProof.Test262.ClassForwardArgs.Pair
#print axioms JsProof.Test262.ClassForwardArgs.Pair.values
#print axioms JsProof.Test262.ClassForwardArgs.Observed
#print axioms JsProof.Test262.ClassForwardArgs.Matches
#print axioms JsProof.Test262.ClassForwardArgs.matchesArgs
#print axioms JsProof.Test262.ClassForwardArgs.Inspected
#print axioms JsProof.Test262.ClassForwardArgs.inspected_iff
#print axioms JsProof.Test262.ClassForwardArgs.zero
#print axioms JsProof.Test262.ClassForwardArgs.counts
#print axioms JsProof.Test262.ClassForwardArgs.start
#print axioms JsProof.Test262.ClassForwardArgs.born
#print axioms JsProof.Test262.ClassForwardArgs.raised
#print axioms JsProof.Test262.ClassForwardArgs.Read
#print axioms JsProof.Test262.ClassForwardArgs.Incremented
#print axioms JsProof.Test262.ClassForwardArgs.bump
#print axioms JsProof.Test262.ClassForwardArgs.writes
#print axioms JsProof.Test262.ClassForwardArgs.frame
#print axioms JsProof.Test262.ClassForwardArgs.accepted
#print axioms JsProof.Test262.ClassForwardArgs.Child
#print axioms JsProof.Test262.ClassForwardArgs.Program
#print axioms JsProof.Test262.ClassForwardArgs.beforeBase
#print axioms JsProof.Test262.ClassForwardArgs.afterBase
#print axioms JsProof.Test262.ClassForwardArgs.beforeSub
#print axioms JsProof.Test262.ClassForwardArgs.inSub
#print axioms JsProof.Test262.ClassForwardArgs.afterSub
#print axioms JsProof.Test262.ClassForwardArgs.beforeSecond
#print axioms JsProof.Test262.ClassForwardArgs.inSecond
#print axioms JsProof.Test262.ClassForwardArgs.finalHeap
#print axioms JsProof.Test262.ClassForwardArgs.Constructed
#print axioms JsProof.Test262.ClassForwardArgs.constructed
#print axioms JsProof.Test262.ClassForwardArgs.Constructed.forwards
#print axioms JsProof.Test262.ClassForwardArgs.Derived
#print axioms JsProof.Test262.ClassForwardArgs.derived
#print axioms JsProof.Test262.ClassForwardArgs.Access
#print axioms JsProof.Test262.ClassForwardArgs.Claims
#print axioms JsProof.Test262.ClassForwardArgs.Effects
#print axioms JsProof.Test262.ClassForwardArgs.lex
#print axioms JsProof.Test262.ClassForwardArgs.small
#print axioms JsProof.Test262.ClassForwardArgs.assertion
#print axioms JsProof.Test262.ClassForwardArgs.checks
#print axioms JsProof.Test262.ClassForwardArgs.pair
#print axioms JsProof.Test262.ClassForwardArgs.instanceLine
#print axioms JsProof.Test262.ClassForwardArgs.subclass
#print axioms JsProof.Test262.ClassForwardArgs.parse
#print axioms JsProof.Test262.ClassForwardArgs.approved
#print axioms JsProof.Test262.ClassForwardArgs.approved_iff
#print axioms JsProof.Test262.ClassForwardArgs.Pass
#print axioms JsProof.Test262.ClassForwardArgs.verified
#print axioms JsProof.Test262.ClassForwardArgs.Pass.replay
