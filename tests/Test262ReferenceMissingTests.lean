import Test262ReferenceMissing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ReferenceMissing.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def strictTest (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => strictCheck p

theorem guarded : strictTest
    "assert.throws(Test262Error,function(){throw new Test262Error();b=11;});" = true := by kernel_rfl

theorem unreachable : strictTest
    "assert.throws(ReferenceError,function(){throw new Test262Error();b=11;});" = false := by kernel_rfl

theorem bare :
    test "assert.throws(ReferenceError,function(){typeof x;});" = false := by kernel_rfl

theorem extra : strictTest
    "assert.throws(ReferenceError,function(){eval('_8_7_2_1 = 11; b = 11;');});" = false := by kernel_rfl

theorem afterThrow : strictTest
    "assert.throws(Test262Error,function(){throw new Test262Error();});" = false := by kernel_rfl

theorem restricted : strictTest
    "assert.throws(Test262Error,function(){throw\nnew Test262Error();b=11;});" = false := by kernel_rfl

theorem computed : test
    "assert.throws(ReferenceError,function(){typeof x.x;});" = true := by kernel_rfl

theorem loose :
    test "assert.throws(ReferenceError,function(){b=11;});" = false := by kernel_rfl

theorem triggered : strictTest
    "assert.throws(ReferenceError,function(){eval('_8_7_2_1 = 11;');});" = true := by kernel_rfl

theorem twice :
    test ("try{object[1];throw new Test262Error('w'+(object[1]));}" ++
      "catch(e){if((e instanceof ReferenceError)!==true){throw new Test262Error('x'+(e));}}" ++
      "try{object.prop;throw new Test262Error('y'+(object.prop));}" ++
      "catch(e){if((e instanceof ReferenceError)!==true){throw new Test262Error('z'+(e));}}")
      = true := by kernel_rfl

end JsProof.Test262.ReferenceMissing.Tests

#print axioms JsProof.Test262.ReferenceMissing.Heap
#print axioms JsProof.Test262.ReferenceMissing.Completion
#print axioms JsProof.Test262.ReferenceMissing.Reply
#print axioms JsProof.Test262.ReferenceMissing.Scope
#print axioms JsProof.Test262.ReferenceMissing.ErrorKind
#print axioms JsProof.Test262.ReferenceMissing.ErrorKind.name
#print axioms JsProof.Test262.ReferenceMissing.ErrorKind.ctor
#print axioms JsProof.Test262.ReferenceMissing.ErrorKind.proto
#print axioms JsProof.Test262.ReferenceMissing.prototype
#print axioms JsProof.Test262.ReferenceMissing.global
#print axioms JsProof.Test262.ReferenceMissing.initial
#print axioms JsProof.Test262.ReferenceMissing.make
#print axioms JsProof.Test262.ReferenceMissing.raise
#print axioms JsProof.Test262.ReferenceMissing.reference
#print axioms JsProof.Test262.ReferenceMissing.ctx
#print axioms JsProof.Test262.ReferenceMissing.callback
#print axioms JsProof.Test262.ReferenceMissing.assign
#print axioms JsProof.Test262.ReferenceMissing.strictFailure
#print axioms JsProof.Test262.ReferenceMissing.sloppyWrite
#print axioms JsProof.Test262.ReferenceMissing.chainTypeof
#print axioms JsProof.Test262.ReferenceMissing.member
#print axioms JsProof.Test262.ReferenceMissing.contrast
#print axioms JsProof.Test262.ReferenceMissing.fresh
#print axioms JsProof.Test262.ReferenceMissing.passAfter
#print axioms JsProof.Test262.ReferenceMissing.interrupted
#print axioms JsProof.Test262.ReferenceMissing.get
#print axioms JsProof.Test262.ReferenceMissing.observed
#print axioms JsProof.Test262.ReferenceMissing.Body
#print axioms JsProof.Test262.ReferenceMissing.Program
#print axioms JsProof.Test262.ReferenceMissing.Program.onlyStrict
#print axioms JsProof.Test262.ReferenceMissing.inner
#print axioms JsProof.Test262.ReferenceMissing.evalScope
#print axioms JsProof.Test262.ReferenceMissing.engine
#print axioms JsProof.Test262.ReferenceMissing.invoke
#print axioms JsProof.Test262.ReferenceMissing.unbound
#print axioms JsProof.Test262.ReferenceMissing.execute
#print axioms JsProof.Test262.ReferenceMissing.harness
#print axioms JsProof.Test262.ReferenceMissing.attempt
#print axioms JsProof.Test262.ReferenceMissing.run
#print axioms JsProof.Test262.ReferenceMissing.requested
#print axioms JsProof.Test262.ReferenceMissing.second
#print axioms JsProof.Test262.ReferenceMissing.final
#print axioms JsProof.Test262.ReferenceMissing.finish
#print axioms JsProof.Test262.ReferenceMissing.succeeds
#print axioms JsProof.Test262.ReferenceMissing.check
#print axioms JsProof.Test262.ReferenceMissing.strictCheck
#print axioms JsProof.Test262.ReferenceMissing.dynamic
#print axioms JsProof.Test262.ReferenceMissing.actual
#print axioms JsProof.Test262.ReferenceMissing.caught
#print axioms JsProof.Test262.ReferenceMissing.published
#print axioms JsProof.Test262.ReferenceMissing.nonstrict
#print axioms JsProof.Test262.ReferenceMissing.Matches
#print axioms JsProof.Test262.ReferenceMissing.succeeds_iff
#print axioms JsProof.Test262.ReferenceMissing.passed
#print axioms JsProof.Test262.ReferenceMissing.Tokens
#print axioms JsProof.Test262.ReferenceMissing.lex
#print axioms JsProof.Test262.ReferenceMissing.Read.cause
#print axioms JsProof.Test262.ReferenceMissing.Read.throwing
#print axioms JsProof.Test262.ReferenceMissing.Read.assignment
#print axioms JsProof.Test262.ReferenceMissing.Read.innerSyntax
#print axioms JsProof.Test262.ReferenceMissing.Read.body
#print axioms JsProof.Test262.ReferenceMissing.Read.assertion
#print axioms JsProof.Test262.ReferenceMissing.Read.access
#print axioms JsProof.Test262.ReferenceMissing.Read.fail
#print axioms JsProof.Test262.ReferenceMissing.Read.attempt
#print axioms JsProof.Test262.ReferenceMissing.Read.script
#print axioms JsProof.Test262.ReferenceMissing.parse
#print axioms JsProof.Test262.ReferenceMissing.parse_iff
#print axioms JsProof.Test262.ReferenceMissing.Pass
#print axioms JsProof.Test262.ReferenceMissing.pass
#print axioms JsProof.Test262.ReferenceMissing.pass_both
#print axioms JsProof.Test262.ReferenceMissing.pass_strict
#print axioms JsProof.Test262.ReferenceMissing.replay
#print axioms JsProof.Test262.ReferenceMissing.Tests.guarded
#print axioms JsProof.Test262.ReferenceMissing.Tests.unreachable
#print axioms JsProof.Test262.ReferenceMissing.Tests.bare
#print axioms JsProof.Test262.ReferenceMissing.Tests.extra
#print axioms JsProof.Test262.ReferenceMissing.Tests.afterThrow
#print axioms JsProof.Test262.ReferenceMissing.Tests.restricted
#print axioms JsProof.Test262.ReferenceMissing.Tests.computed
#print axioms JsProof.Test262.ReferenceMissing.Tests.loose
#print axioms JsProof.Test262.ReferenceMissing.Tests.triggered
#print axioms JsProof.Test262.ReferenceMissing.Tests.twice
