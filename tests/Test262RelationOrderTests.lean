import Test262RelationOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.RelationOrder.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def looseTest (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds true p

def lhs := "var x='MAX_VALUE';if(x in (x='changed',Number)!==true){throw new Test262Error('pre');}"
def sloppy := "if((OBJECT=Object,{}) instanceof OBJECT!==true){throw new Test262Error('sloppy');}"
def caught := "var x=function(){throw 'first';};var y=function(){throw 'next';};try{x() in y();throw new Test262Error('missing'+(x() in y()));}catch(e){if(e==='next'){throw new Test262Error('right');}else{if(e!=='first'){throw new Test262Error('wrong'+(e));}}}"

theorem keepsLeft : test lhs = true := by kernel_rfl
theorem noImplicitStrict : test sloppy = false := by kernel_rfl
theorem looseSuccess : looseTest sloppy = true := by kernel_rfl
theorem leftFirst : test caught = true := by kernel_rfl

theorem inherited : test "var x={};if(!('valueOf' in x)){throw new Test262Error('parent');}" = true := by kernel_rfl
theorem hole : test "var x={};x.hole=undefined;if(!('hole' in x)){throw new Test262Error('presence');}" = true := by kernel_rfl
theorem wrongMissing : test "var x={};if(!('hole' in x)){throw new Test262Error('absent');}" = false := by kernel_rfl
theorem wrongError : test "try{x in Number;throw new Test262Error('missing');}catch(e){if(e instanceof TypeError!==true){throw new Test262Error('wrong');}}" = false := by kernel_rfl
theorem rightFromLeft : test "var x=1;if((x=Array,[]) instanceof x!==true){throw new Test262Error('next');}" = true := by kernel_rfl
theorem wrongCtor : test "var x=new Error;if(!(x instanceof ReferenceError)){throw new Test262Error('subclass');}" = false := by kernel_rfl
theorem parentCtor : test "var x=new ReferenceError;if(!(x instanceof Error)){throw new Test262Error('parent');}" = true := by kernel_rfl
theorem noSuffix : test (lhs ++ "1;") = false := by kernel_rfl
theorem noIndirect : test "var x=Function;var y=new x;if(!(y instanceof Function)){throw new Test262Error('indirect');}" = false := by kernel_rfl
theorem noRestricted : test "var x=function(){throw\n'a';};if(x instanceof Function){throw new Test262Error('newline');}" = false := by kernel_rfl

theorem ownMessage :
    test "var x={};if(x.hasOwnProperty('phylum')){throw new Test262Error('owned '+(x.hasOwnProperty('phylum')));}" = true := by kernel_rfl

theorem rejectExtraArgument :
    test "var x={};if(x.hasOwnProperty('phylum')){throw new Test262Error('owned '+(x.hasOwnProperty('phylum',1)));}" = false := by kernel_rfl

end JsProof.Test262.RelationOrder.Tests

#print axioms JsProof.Test262.RelationOrder.V
#print axioms JsProof.Test262.RelationOrder.InstanceOps
#print axioms JsProof.Test262.RelationOrder.InstanceOps.fallback
#print axioms JsProof.Test262.RelationOrder.InstanceOps.after
#print axioms JsProof.Test262.RelationOrder.InstanceOps.run
#print axioms JsProof.Test262.RelationOrder.InstanceOps.Applied
#print axioms JsProof.Test262.RelationOrder.InstanceOps.run_iff
#print axioms JsProof.Test262.RelationOrder.InstanceOps.get_abrupt
#print axioms JsProof.Test262.RelationOrder.InstanceOps.forwarded
#print axioms JsProof.Test262.RelationOrder.InstanceOps.noncallable
#print axioms JsProof.Test262.RelationOrder.InstanceOps.absent
#print axioms JsProof.Test262.RelationOrder.Member.run
#print axioms JsProof.Test262.RelationOrder.Member.Applied
#print axioms JsProof.Test262.RelationOrder.Member.run_iff
#print axioms JsProof.Test262.RelationOrder.Member.presence
#print axioms JsProof.Test262.RelationOrder.Member.nonobject
#print axioms JsProof.Test262.RelationOrder.Token
#print axioms JsProof.Test262.RelationOrder.Tokens
#print axioms JsProof.Test262.RelationOrder.Tag
#print axioms JsProof.Test262.RelationOrder.lex
#print axioms JsProof.Test262.RelationOrder.units
#print axioms JsProof.Test262.RelationOrder.key
#print axioms JsProof.Test262.RelationOrder.text
#print axioms JsProof.Test262.RelationOrder.num
#print axioms JsProof.Test262.RelationOrder.Body
#print axioms JsProof.Test262.RelationOrder.Atom
#print axioms JsProof.Test262.RelationOrder.Term
#print axioms JsProof.Test262.RelationOrder.Operator
#print axioms JsProof.Test262.RelationOrder.Binary
#print axioms JsProof.Test262.RelationOrder.Test
#print axioms JsProof.Test262.RelationOrder.Caught
#print axioms JsProof.Test262.RelationOrder.Statement
#print axioms JsProof.Test262.RelationOrder.Program
#print axioms JsProof.Test262.RelationOrder.localName
#print axioms JsProof.Test262.RelationOrder.fieldName
#print axioms JsProof.Test262.RelationOrder.display
#print axioms JsProof.Test262.RelationOrder.root
#print axioms JsProof.Test262.RelationOrder.State
#print axioms JsProof.Test262.RelationOrder.Store
#print axioms JsProof.Test262.RelationOrder.maxValue
#print axioms JsProof.Test262.RelationOrder.tag
#print axioms JsProof.Test262.RelationOrder.method
#print axioms JsProof.Test262.RelationOrder.prop
#print axioms JsProof.Test262.RelationOrder.constructor
#print axioms JsProof.Test262.RelationOrder.proto
#print axioms JsProof.Test262.RelationOrder.initial
#print axioms JsProof.Test262.RelationOrder.dormant
#print axioms JsProof.Test262.RelationOrder.read
#print axioms JsProof.Test262.RelationOrder.write
#print axioms JsProof.Test262.RelationOrder.read_iff
#print axioms JsProof.Test262.RelationOrder.write_iff
#print axioms JsProof.Test262.RelationOrder.callable
#print axioms JsProof.Test262.RelationOrder.ordinary
#print axioms JsProof.Test262.RelationOrder.instanceOps
#print axioms JsProof.Test262.RelationOrder.inherited
#print axioms JsProof.Test262.RelationOrder.inherited_primitive
#print axioms JsProof.Test262.RelationOrder.walked
#print axioms JsProof.Test262.RelationOrder.keyOf
#print axioms JsProof.Test262.RelationOrder.operate
#print axioms JsProof.Test262.RelationOrder.Operated
#print axioms JsProof.Test262.RelationOrder.operate_iff
#print axioms JsProof.Test262.RelationOrder.bind
#print axioms JsProof.Test262.RelationOrder.find
#print axioms JsProof.Test262.RelationOrder.lookup
#print axioms JsProof.Test262.RelationOrder.binding
#print axioms JsProof.Test262.RelationOrder.place
#print axioms JsProof.Test262.RelationOrder.throwing
#print axioms JsProof.Test262.RelationOrder.reference
#print axioms JsProof.Test262.RelationOrder.closure
#print axioms JsProof.Test262.RelationOrder.userInit
#print axioms JsProof.Test262.RelationOrder.construct
#print axioms JsProof.Test262.RelationOrder.applyRoot
#print axioms JsProof.Test262.RelationOrder.invoke
#print axioms JsProof.Test262.RelationOrder.atom
#print axioms JsProof.Test262.RelationOrder.term
#print axioms JsProof.Test262.RelationOrder.assigned
#print axioms JsProof.Test262.RelationOrder.unbound
#print axioms JsProof.Test262.RelationOrder.binary
#print axioms JsProof.Test262.RelationOrder.Evaluated
#print axioms JsProof.Test262.RelationOrder.left_abrupt
#print axioms JsProof.Test262.RelationOrder.right_abrupt
#print axioms JsProof.Test262.RelationOrder.retained
#print axioms JsProof.Test262.RelationOrder.binary_iff
#print axioms JsProof.Test262.RelationOrder.overwrite
#print axioms JsProof.Test262.RelationOrder.suppressed
#print axioms JsProof.Test262.RelationOrder.catchValue
#print axioms JsProof.Test262.RelationOrder.handler
#print axioms JsProof.Test262.RelationOrder.attempt
#print axioms JsProof.Test262.RelationOrder.Attempted
#print axioms JsProof.Test262.RelationOrder.attempt_iff
#print axioms JsProof.Test262.RelationOrder.abrupt_required
#print axioms JsProof.Test262.RelationOrder.expect
#print axioms JsProof.Test262.RelationOrder.expect_iff
#print axioms JsProof.Test262.RelationOrder.agree
#print axioms JsProof.Test262.RelationOrder.Agree
#print axioms JsProof.Test262.RelationOrder.agree_iff
#print axioms JsProof.Test262.RelationOrder.target
#print axioms JsProof.Test262.RelationOrder.absentOwn
#print axioms JsProof.Test262.RelationOrder.inspect
#print axioms JsProof.Test262.RelationOrder.test
#print axioms JsProof.Test262.RelationOrder.Tested
#print axioms JsProof.Test262.RelationOrder.test_iff
#print axioms JsProof.Test262.RelationOrder.hoist
#print axioms JsProof.Test262.RelationOrder.prepared
#print axioms JsProof.Test262.RelationOrder.exec
#print axioms JsProof.Test262.RelationOrder.Executed
#print axioms JsProof.Test262.RelationOrder.exec_iff
#print axioms JsProof.Test262.RelationOrder.run
#print axioms JsProof.Test262.RelationOrder.Runs
#print axioms JsProof.Test262.RelationOrder.run_iff
#print axioms JsProof.Test262.RelationOrder.Runs.each
#print axioms JsProof.Test262.RelationOrder.Runs.throws
#print axioms JsProof.Test262.RelationOrder.Read.word
#print axioms JsProof.Test262.RelationOrder.Read.string
#print axioms JsProof.Test262.RelationOrder.Read.noLine
#print axioms JsProof.Test262.RelationOrder.Read.localId
#print axioms JsProof.Test262.RelationOrder.Read.referenceId
#print axioms JsProof.Test262.RelationOrder.Read.boolean
#print axioms JsProof.Test262.RelationOrder.Read.literal
#print axioms JsProof.Test262.RelationOrder.Read.objectLiteral
#print axioms JsProof.Test262.RelationOrder.Read.body
#print axioms JsProof.Test262.RelationOrder.Read.atom
#print axioms JsProof.Test262.RelationOrder.Read.operand
#print axioms JsProof.Test262.RelationOrder.Read.relation
#print axioms JsProof.Test262.RelationOrder.Read.enclosed
#print axioms JsProof.Test262.RelationOrder.Read.notEqual
#print axioms JsProof.Test262.RelationOrder.Read.positive
#print axioms JsProof.Test262.RelationOrder.Read.inspect
#print axioms JsProof.Test262.RelationOrder.Read.condition
#print axioms JsProof.Test262.RelationOrder.Read.diagnostic
#print axioms JsProof.Test262.RelationOrder.Read.failure
#print axioms JsProof.Test262.RelationOrder.Read.conditional
#print axioms JsProof.Test262.RelationOrder.Read.errorCase
#print axioms JsProof.Test262.RelationOrder.Read.stringCase
#print axioms JsProof.Test262.RelationOrder.Read.attempt
#print axioms JsProof.Test262.RelationOrder.Read.assignment
#print axioms JsProof.Test262.RelationOrder.Read.declaration
#print axioms JsProof.Test262.RelationOrder.Read.functionDecl
#print axioms JsProof.Test262.RelationOrder.Read.statement
#print axioms JsProof.Test262.RelationOrder.Read.statements
#print axioms JsProof.Test262.RelationOrder.Read.probe
#print axioms JsProof.Test262.RelationOrder.parse
#print axioms JsProof.Test262.RelationOrder.succeeds
#print axioms JsProof.Test262.RelationOrder.check
#print axioms JsProof.Test262.RelationOrder.Effects
#print axioms JsProof.Test262.RelationOrder.succeeds_iff
#print axioms JsProof.Test262.RelationOrder.check_iff
#print axioms JsProof.Test262.RelationOrder.Pass
#print axioms JsProof.Test262.RelationOrder.pass_both
#print axioms JsProof.Test262.RelationOrder.pass_sloppy
#print axioms JsProof.Test262.RelationOrder.replay
#print axioms JsProof.Test262.RelationOrder.Tests.keepsLeft
#print axioms JsProof.Test262.RelationOrder.Tests.noImplicitStrict
#print axioms JsProof.Test262.RelationOrder.Tests.looseSuccess
#print axioms JsProof.Test262.RelationOrder.Tests.leftFirst
#print axioms JsProof.Test262.RelationOrder.Tests.inherited
#print axioms JsProof.Test262.RelationOrder.Tests.hole
#print axioms JsProof.Test262.RelationOrder.Tests.wrongMissing
#print axioms JsProof.Test262.RelationOrder.Tests.wrongError
#print axioms JsProof.Test262.RelationOrder.Tests.rightFromLeft
#print axioms JsProof.Test262.RelationOrder.Tests.wrongCtor
#print axioms JsProof.Test262.RelationOrder.Tests.parentCtor
#print axioms JsProof.Test262.RelationOrder.Tests.noSuffix
#print axioms JsProof.Test262.RelationOrder.Tests.noIndirect
#print axioms JsProof.Test262.RelationOrder.Tests.noRestricted

#print axioms JsProof.Test262.RelationOrder.Tests.ownMessage
#print axioms JsProof.Test262.RelationOrder.Tests.rejectExtraArgument
