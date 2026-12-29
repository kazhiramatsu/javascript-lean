import Test262ReferenceLineage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ReferenceLineage.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def assignment (name body : String) :=
  "var x=Object.preventExtensions({});var y={};try{x." ++ name ++
    "=y;}catch(err){" ++ body ++
    "}if(Object.getPrototypeOf(x)!==Object.prototype){throw new Test262Error('closed');}"

theorem optional : test (assignment "__proto__" "") = true := by kernel_rfl

theorem swap : test (assignment "__proto__" "x=y;") = false := by kernel_rfl

theorem property : test (assignment "prototype" "") = false := by kernel_rfl

theorem missing : (Closed.caught false (Closed.ready false)).map Prod.fst = some false :=
  by kernel_rfl

theorem present : (Closed.caught false (Closed.ready true)).map Prod.fst = some true :=
  by kernel_rfl

theorem strict : (Closed.caught true (Closed.ready false)).map Prod.fst = some true :=
  by kernel_rfl

theorem math :
    test "assert.throws(TypeError,function(){var objMath=new /* ns */ Math;});" = true :=
  by kernel_rfl

theorem wrongClass :
    test "assert.throws(ReferenceError,function(){var objMath=new Math;});" = false :=
  by kernel_rfl

theorem reversed : check (.replace [true,true,true,false,true,true,true,true]) = false :=
  by kernel_rfl

theorem duplicate : check (.brands [true,true,false,false,false]) = false := by kernel_rfl

theorem ctor : test ("var objInstance=new Object;if(objInstance.constructor!==Object){" ++
    "throw new Test262Error('1'+(objInstance.constructor));}" ++
    "var numInstance=new Number;if(numInstance.constructor!==Number){" ++
    "throw new Test262Error('2'+(numInstance.constructor));}") = true := by kernel_rfl

end JsProof.Test262.ReferenceLineage.Tests

#print axioms JsProof.Test262.ReferenceLineage.Brand
#print axioms JsProof.Test262.ReferenceLineage.Brand.id
#print axioms JsProof.Test262.ReferenceLineage.Brand.label
#print axioms JsProof.Test262.ReferenceLineage.Brand.prototype
#print axioms JsProof.Test262.ReferenceLineage.proto
#print axioms JsProof.Test262.ReferenceLineage.root
#print axioms JsProof.Test262.ReferenceLineage.globalObject
#print axioms JsProof.Test262.ReferenceLineage.baseObject
#print axioms JsProof.Test262.ReferenceLineage.hasInstanceKey
#print axioms JsProof.Test262.ReferenceLineage.functionProto
#print axioms JsProof.Test262.ReferenceLineage.initial
#print axioms JsProof.Test262.ReferenceLineage.box
#print axioms JsProof.Test262.ReferenceLineage.instanceOps
#print axioms JsProof.Test262.ReferenceLineage.instanceOf
#print axioms JsProof.Test262.ReferenceLineage.query
#print axioms JsProof.Test262.ReferenceLineage.empty
#print axioms JsProof.Test262.ReferenceLineage.constructor
#print axioms JsProof.Test262.ReferenceLineage.method
#print axioms JsProof.Test262.ReferenceLineage.lookup_own
#print axioms JsProof.Test262.ReferenceLineage.queried
#print axioms JsProof.Test262.ReferenceLineage.Owner
#print axioms JsProof.Test262.ReferenceLineage.owner
#print axioms JsProof.Test262.ReferenceLineage.test
#print axioms JsProof.Test262.ReferenceLineage.declared
#print axioms JsProof.Test262.ReferenceLineage.prepare
#print axioms JsProof.Test262.ReferenceLineage.swap
#print axioms JsProof.Test262.ReferenceLineage.replacement
#print axioms JsProof.Test262.ReferenceLineage.bindings
#print axioms JsProof.Test262.ReferenceLineage.before
#print axioms JsProof.Test262.ReferenceLineage.after
#print axioms JsProof.Test262.ReferenceLineage.endHeap
#print axioms JsProof.Test262.ReferenceLineage.prepared
#print axioms JsProof.Test262.ReferenceLineage.replaced
#print axioms JsProof.Test262.ReferenceLineage.distinct
#print axioms JsProof.Test262.ReferenceLineage.existing
#print axioms JsProof.Test262.ReferenceLineage.brands
#print axioms JsProof.Test262.ReferenceLineage.inspect
#print axioms JsProof.Test262.ReferenceLineage.inspectAll
#print axioms JsProof.Test262.ReferenceLineage.instances
#print axioms JsProof.Test262.ReferenceLineage.objectHeap
#print axioms JsProof.Test262.ReferenceLineage.ordinaryInstance
#print axioms JsProof.Test262.ReferenceLineage.measured
#print axioms JsProof.Test262.ReferenceLineage.membership
#print axioms JsProof.Test262.ReferenceLineage.checkCtor
#print axioms JsProof.Test262.ReferenceLineage.constructors
#print axioms JsProof.Test262.ReferenceLineage.ctorHeap
#print axioms JsProof.Test262.ReferenceLineage.matching
#print axioms JsProof.Test262.ReferenceLineage.newMath
#print axioms JsProof.Test262.ReferenceLineage.math
#print axioms JsProof.Test262.ReferenceLineage.errorHeap
#print axioms JsProof.Test262.ReferenceLineage.rejects_math
#print axioms JsProof.Test262.ReferenceLineage.Closed.lock
#print axioms JsProof.Test262.ReferenceLineage.Closed.init
#print axioms JsProof.Test262.ReferenceLineage.Closed.ready
#print axioms JsProof.Test262.ReferenceLineage.Closed.invoke
#print axioms JsProof.Test262.ReferenceLineage.Closed.assign
#print axioms JsProof.Test262.ReferenceLineage.Closed.caught
#print axioms JsProof.Test262.ReferenceLineage.Closed.observe
#print axioms JsProof.Test262.ReferenceLineage.Closed.run
#print axioms JsProof.Test262.ReferenceLineage.Closed.setter
#print axioms JsProof.Test262.ReferenceLineage.Closed.route
#print axioms JsProof.Test262.ReferenceLineage.Closed.resolved
#print axioms JsProof.Test262.ReferenceLineage.Closed.preserved
#print axioms JsProof.Test262.ReferenceLineage.Tokens
#print axioms JsProof.Test262.ReferenceLineage.lex
#print axioms JsProof.Test262.ReferenceLineage.Program
#print axioms JsProof.Test262.ReferenceLineage.Read.expected
#print axioms JsProof.Test262.ReferenceLineage.Read.name
#print axioms JsProof.Test262.ReferenceLineage.Read.probe
#print axioms JsProof.Test262.ReferenceLineage.Read.simple
#print axioms JsProof.Test262.ReferenceLineage.Read.replacement
#print axioms JsProof.Test262.ReferenceLineage.Read.brand
#print axioms JsProof.Test262.ReferenceLineage.Read.each
#print axioms JsProof.Test262.ReferenceLineage.Read.instances
#print axioms JsProof.Test262.ReferenceLineage.Read.constructor
#print axioms JsProof.Test262.ReferenceLineage.Read.pair
#print axioms JsProof.Test262.ReferenceLineage.Read.math
#print axioms JsProof.Test262.ReferenceLineage.Read.closed
#print axioms JsProof.Test262.ReferenceLineage.Read.script
#print axioms JsProof.Test262.ReferenceLineage.parse
#print axioms JsProof.Test262.ReferenceLineage.parse_iff
#print axioms JsProof.Test262.ReferenceLineage.Matches
#print axioms JsProof.Test262.ReferenceLineage.check
#print axioms JsProof.Test262.ReferenceLineage.check_iff
#print axioms JsProof.Test262.ReferenceLineage.Pass
#print axioms JsProof.Test262.ReferenceLineage.pass_both
#print axioms JsProof.Test262.ReferenceLineage.replay
#print axioms JsProof.Test262.ReferenceLineage.Tests.optional
#print axioms JsProof.Test262.ReferenceLineage.Tests.swap
#print axioms JsProof.Test262.ReferenceLineage.Tests.property
#print axioms JsProof.Test262.ReferenceLineage.Tests.missing
#print axioms JsProof.Test262.ReferenceLineage.Tests.present
#print axioms JsProof.Test262.ReferenceLineage.Tests.strict
#print axioms JsProof.Test262.ReferenceLineage.Tests.math
#print axioms JsProof.Test262.ReferenceLineage.Tests.wrongClass
#print axioms JsProof.Test262.ReferenceLineage.Tests.reversed
#print axioms JsProof.Test262.ReferenceLineage.Tests.duplicate
#print axioms JsProof.Test262.ReferenceLineage.Tests.ctor
