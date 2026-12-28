import Test262EvalStrictness
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalStrictness.Tests

open FunctionAccess (Mode)

def accepts (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some p => check p
    | none => false
  | .error _ => false

def scopeCase (source : String) := "var err; eval(" ++ source ++ ");" ++
  "try{ f; }catch(exception){err=exception;} assert.sameValue(err.constructor,ReferenceError);"

theorem lineContinuation :
    accepts .sloppy (scopeCase "'\\\n  \"use strict\";\\\n  switch(1){default:function f(){}}'") =
      true := by kernel_rfl

theorem noDirective :
    accepts .sloppy (scopeCase "'switch(1){default:function f(){}}'") = false := by kernel_rfl

theorem callerMakesStrict :
    accepts .strict (scopeCase "'switch(1){case 1:function f(){}}'") = true := by kernel_rfl

theorem escapedLookalike :
    accepts .sloppy (scopeCase "'\"use\\\\x20strict\";{function f(){}}'") = false := by kernel_rfl

theorem indirectNoCaller :
    accepts .both "var err; (0,eval)('{function f(){}}'); try{f;}catch(exception){err=exception;}assert.sameValue(err.constructor,ReferenceError);" =
      false := by kernel_rfl

theorem indirectOwn :
    accepts .both "var err; (0,eval)('\"use strict\";{function f(){}}'); try{f;}catch(exception){err=exception;}assert.sameValue(err.constructor,ReferenceError);" =
      true := by kernel_rfl

theorem strictAssignment :
    accepts .both "assert.throws(ReferenceError,function(){eval('\"use strict\"; unresolvable=null;');});" =
      true := by kernel_rfl

theorem illegalAssumption :
    accepts .both "assert.throws(ReferenceError,function(){eval('unresolvable=null;');});" =
      false := by kernel_rfl

def counts (n : String) :=
  "var count=0;(0,eval)('var static; count+=1;');assert.sameValue(count,1);" ++
  "(0,eval)('with({}){} count+=1;');assert.sameValue(count," ++ n ++ ");" ++
  "(0,eval)('unresolvable=null; count+=1;');assert.sameValue(count,3);"

theorem incidentalStrictness : accepts .strict (counts "2") = true := by kernel_rfl
theorem wrongOrder : accepts .strict (counts "1") = false := by kernel_rfl
theorem modeMismatch : accepts .sloppy (counts "2") = false := by kernel_rfl

theorem noExtra :
    accepts .strict (scopeCase "'{function f(){}}'" ++ "f();") = false := by kernel_rfl

end JsProof.Test262.EvalStrictness.Tests

#print axioms JsProof.Test262.EvalStrictness.ctor
#print axioms JsProof.Test262.EvalStrictness.proto
#print axioms JsProof.Test262.EvalStrictness.referencePrototype
#print axioms JsProof.Test262.EvalStrictness.realm
#print axioms JsProof.Test262.EvalStrictness.start
#print axioms JsProof.Test262.EvalStrictness.intrinsic
#print axioms JsProof.Test262.EvalStrictness.errorObject
#print axioms JsProof.Test262.EvalStrictness.reference
#print axioms JsProof.Test262.EvalStrictness.inherited
#print axioms JsProof.Test262.EvalStrictness.fresh
#print axioms JsProof.Test262.EvalStrictness.inherited_reference
#print axioms JsProof.Test262.EvalStrictness.Place
#print axioms JsProof.Test262.EvalStrictness.Place.form
#print axioms JsProof.Test262.EvalStrictness.Place.raw
#print axioms JsProof.Test262.EvalStrictness.privateFrame
#print axioms JsProof.Test262.EvalStrictness.strictBlock
#print axioms JsProof.Test262.EvalStrictness.selected
#print axioms JsProof.Test262.EvalStrictness.no_publication
#print axioms JsProof.Test262.EvalStrictness.throwMissing
#print axioms JsProof.Test262.EvalStrictness.readF
#print axioms JsProof.Test262.EvalStrictness.unresolvable
#print axioms JsProof.Test262.EvalStrictness.missing_write
#print axioms JsProof.Test262.EvalStrictness.Before
#print axioms JsProof.Test262.EvalStrictness.Body
#print axioms JsProof.Test262.EvalStrictness.UnitBody
#print axioms JsProof.Test262.EvalStrictness.trim
#print axioms JsProof.Test262.EvalStrictness.directive
#print axioms JsProof.Test262.EvalStrictness.exact_text
#print axioms JsProof.Test262.EvalStrictness.body
#print axioms JsProof.Test262.EvalStrictness.readBody
#print axioms JsProof.Test262.EvalStrictness.Recovered
#print axioms JsProof.Test262.EvalStrictness.recovered
#print axioms JsProof.Test262.EvalStrictness.stepBefore
#print axioms JsProof.Test262.EvalStrictness.next
#print axioms JsProof.Test262.EvalStrictness.next_exact
#print axioms JsProof.Test262.EvalStrictness.addOne
#print axioms JsProof.Test262.EvalStrictness.evaluate
#print axioms JsProof.Test262.EvalStrictness.decode
#print axioms JsProof.Test262.EvalStrictness.engine
#print axioms JsProof.Test262.EvalStrictness.invoke
#print axioms JsProof.Test262.EvalStrictness.invoke_iff
#print axioms JsProof.Test262.EvalStrictness.strict_only
#print axioms JsProof.Test262.EvalStrictness.errWorld
#print axioms JsProof.Test262.EvalStrictness.afterBlock
#print axioms JsProof.Test262.EvalStrictness.saveCaught
#print axioms JsProof.Test262.EvalStrictness.caught
#print axioms JsProof.Test262.EvalStrictness.checkCaught
#print axioms JsProof.Test262.EvalStrictness.unbound
#print axioms JsProof.Test262.EvalStrictness.BlockRun
#print axioms JsProof.Test262.EvalStrictness.scope
#print axioms JsProof.Test262.EvalStrictness.StrictWrite
#print axioms JsProof.Test262.EvalStrictness.strictWrite
#print axioms JsProof.Test262.EvalStrictness.countWorld
#print axioms JsProof.Test262.EvalStrictness.countAt
#print axioms JsProof.Test262.EvalStrictness.advanceCount
#print axioms JsProof.Test262.EvalStrictness.Increment
#print axioms JsProof.Test262.EvalStrictness.Increment.hits
#print axioms JsProof.Test262.EvalStrictness.Increment.observed
#print axioms JsProof.Test262.EvalStrictness.sawCounter
#print axioms JsProof.Test262.EvalStrictness.CountRun
#print axioms JsProof.Test262.EvalStrictness.ordered
#print axioms JsProof.Test262.EvalStrictness.Scenario
#print axioms JsProof.Test262.EvalStrictness.Program
#print axioms JsProof.Test262.EvalStrictness.Increment.ok
#print axioms JsProof.Test262.EvalStrictness.Increment.ok_iff
#print axioms JsProof.Test262.EvalStrictness.works
#print axioms JsProof.Test262.EvalStrictness.Observed
#print axioms JsProof.Test262.EvalStrictness.works_iff
#print axioms JsProof.Test262.EvalStrictness.check
#print axioms JsProof.Test262.EvalStrictness.check_iff
#print axioms JsProof.Test262.EvalStrictness.lex
#print axioms JsProof.Test262.EvalStrictness.Read.source
#print axioms JsProof.Test262.EvalStrictness.Read.scopeProbe
#print axioms JsProof.Test262.EvalStrictness.Read.strictProbe
#print axioms JsProof.Test262.EvalStrictness.Read.increment
#print axioms JsProof.Test262.EvalStrictness.Read.sequence
#print axioms JsProof.Test262.EvalStrictness.Read.script
#print axioms JsProof.Test262.EvalStrictness.Read.admitted
#print axioms JsProof.Test262.EvalStrictness.read
#print axioms JsProof.Test262.EvalStrictness.read_iff
#print axioms JsProof.Test262.EvalStrictness.Pass
#print axioms JsProof.Test262.EvalStrictness.pass
#print axioms JsProof.Test262.EvalStrictness.pass_both
#print axioms JsProof.Test262.EvalStrictness.replay
#print axioms JsProof.Test262.EvalStrictness.Pass.effects
#print axioms JsProof.Test262.EvalStrictness.Tests.lineContinuation
#print axioms JsProof.Test262.EvalStrictness.Tests.noDirective
#print axioms JsProof.Test262.EvalStrictness.Tests.callerMakesStrict
#print axioms JsProof.Test262.EvalStrictness.Tests.escapedLookalike
#print axioms JsProof.Test262.EvalStrictness.Tests.indirectNoCaller
#print axioms JsProof.Test262.EvalStrictness.Tests.indirectOwn
#print axioms JsProof.Test262.EvalStrictness.Tests.strictAssignment
#print axioms JsProof.Test262.EvalStrictness.Tests.illegalAssumption
#print axioms JsProof.Test262.EvalStrictness.Tests.incidentalStrictness
#print axioms JsProof.Test262.EvalStrictness.Tests.wrongOrder
#print axioms JsProof.Test262.EvalStrictness.Tests.modeMismatch
#print axioms JsProof.Test262.EvalStrictness.Tests.noExtra
