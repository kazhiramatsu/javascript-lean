import Test262EvalMeta
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalMeta.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def arrowScript (line source : String) :=
  "var caught;var f=()" ++ line ++ "=>eval('" ++ source ++ "');try{f();}" ++
  "catch(err){caught=err;}assert.sameValue(typeof caught,'object');" ++
  "assert.sameValue(caught.constructor,SyntaxError);"

theorem topExtends : accepts (arrowScript "" "super.foo;") = true := by kernel_rfl

def protoScript (n : String) :=
  "var superProp=null;var o={test262:null,method(){superProp=eval('super.test262;');}};" ++
  "o.method();assert.sameValue(superProp,undefined);Object.setPrototypeOf(o,{test262:51});" ++
  "o.method();assert.sameValue(superProp," ++ n ++ ");"

theorem live : accepts (protoScript "51") = true := by kernel_rfl
theorem wrongParent : accepts (protoScript "99") = false := by kernel_rfl

theorem lineBeforeArrow : accepts (arrowScript "\n" "new.target;") = false := by kernel_rfl

theorem trailingEffect : accepts (arrowScript "" "super.foo;f();") = false := by kernel_rfl

theorem constructIdentity :
    accepts ("var newTarget=null;var getNewTarget=function(){newTarget=eval('new.target;');};" ++
      "getNewTarget();assert.sameValue(newTarget,undefined);new getNewTarget();" ++
      "assert.sameValue(newTarget,getNewTarget);") = true := by kernel_rfl

theorem unsupportedIsNotAnError :
    accepts (arrowScript "" "notKnown();") = false := by kernel_rfl

theorem ordinaryNewTargetIsValid :
    accepts ("var caught;function f(){try{eval('new.target;');}catch(err){caught=err;}}" ++
      "f();assert.sameValue(typeof caught,'object');assert.sameValue(caught.constructor,SyntaxError);") =
        false := by kernel_rfl

theorem missingMethodSemicolon :
    accepts ("var evaluatedArg=false;var obj={method(){eval('super(evaluatedArg=true);');}}" ++
      "assert.throws(SyntaxError,function(){obj.method();});" ++
      "assert.sameValue(evaluatedArg,false,'did not perform ArgumentsListEvaluation');") =
        false := by kernel_rfl

theorem methodAsi :
    accepts ("var evaluatedArg=false;var obj={method(){eval('super(evaluatedArg=true);');}}\n" ++
      "assert.throws(SyntaxError,function(){obj.method();});" ++
      "assert.sameValue(evaluatedArg,false,'did not perform ArgumentsListEvaluation');") =
        true := by kernel_rfl

theorem computedKeyWritesOnValidRead :
    (property methodSite.frame (GeneratorMeta.ascii "true") (mark initial)).map
      (fun outcome => outcome.2.extra.marker) = some true := by kernel_rfl

theorem derivedCallOutOfScope :
    run ⟨.derived homeId (.object targetId),0⟩ false
      ⟨true,GeneratorMeta.ascii "super();"⟩ initial = none := by kernel_rfl


end JsProof.Test262.EvalMeta.Tests

#print axioms JsProof.Test262.EvalMeta.Flags
#print axioms JsProof.Test262.EvalMeta.Body
#print axioms JsProof.Test262.EvalMeta.payload
#print axioms JsProof.Test262.EvalMeta.inner
#print axioms JsProof.Test262.EvalMeta.Recovered
#print axioms JsProof.Test262.EvalMeta.recovered
#print axioms JsProof.Test262.EvalMeta.Frame
#print axioms JsProof.Test262.EvalMeta.Frame.context
#print axioms JsProof.Test262.EvalMeta.Frame.newTarget
#print axioms JsProof.Test262.EvalMeta.SiteInfo
#print axioms JsProof.Test262.EvalMeta.SiteInfo.env
#print axioms JsProof.Test262.EvalMeta.lexical
#print axioms JsProof.Test262.EvalMeta.independent
#print axioms JsProof.Test262.EvalMeta.Body.leaf
#print axioms JsProof.Test262.EvalMeta.Body.syntaxView
#print axioms JsProof.Test262.EvalMeta.violation
#print axioms JsProof.Test262.EvalMeta.reason_iff
#print axioms JsProof.Test262.EvalMeta.indirect
#print axioms JsProof.Test262.EvalMeta.arrow
#print axioms JsProof.Test262.EvalMeta.ordinary
#print axioms JsProof.Test262.EvalMeta.method
#print axioms JsProof.Test262.EvalMeta.Memory
#print axioms JsProof.Test262.EvalMeta.Heap
#print axioms JsProof.Test262.EvalMeta.syntaxCtor
#print axioms JsProof.Test262.EvalMeta.syntaxProto
#print axioms JsProof.Test262.EvalMeta.targetId
#print axioms JsProof.Test262.EvalMeta.homeId
#print axioms JsProof.Test262.EvalMeta.methodId
#print axioms JsProof.Test262.EvalMeta.home
#print axioms JsProof.Test262.EvalMeta.initial
#print axioms JsProof.Test262.EvalMeta.unexpected
#print axioms JsProof.Test262.EvalMeta.mark
#print axioms JsProof.Test262.EvalMeta.save
#print axioms JsProof.Test262.EvalMeta.property
#print axioms JsProof.Test262.EvalMeta.PropertyRead
#print axioms JsProof.Test262.EvalMeta.property_iff
#print axioms JsProof.Test262.EvalMeta.evaluate
#print axioms JsProof.Test262.EvalMeta.decode
#print axioms JsProof.Test262.EvalMeta.engine
#print axioms JsProof.Test262.EvalMeta.run
#print axioms JsProof.Test262.EvalMeta.Runs
#print axioms JsProof.Test262.EvalMeta.run_iff
#print axioms JsProof.Test262.EvalMeta.syntax_first
#print axioms JsProof.Test262.EvalMeta.clean
#print axioms JsProof.Test262.EvalMeta.arrow_target
#print axioms JsProof.Test262.EvalMeta.indirect_rejected
#print axioms JsProof.Test262.EvalMeta.computed_skip
#print axioms JsProof.Test262.EvalMeta.arguments_skip
#print axioms JsProof.Test262.EvalMeta.ordinaryCall
#print axioms JsProof.Test262.EvalMeta.constructor
#print axioms JsProof.Test262.EvalMeta.construct
#print axioms JsProof.Test262.EvalMeta.ordinaryCall_target
#print axioms JsProof.Test262.EvalMeta.construct_target
#print axioms JsProof.Test262.EvalMeta.afterCall
#print axioms JsProof.Test262.EvalMeta.allocated
#print axioms JsProof.Test262.EvalMeta.target_pair
#print axioms JsProof.Test262.EvalMeta.methodSite
#print axioms JsProof.Test262.EvalMeta.methodCall
#print axioms JsProof.Test262.EvalMeta.parent
#print axioms JsProof.Test262.EvalMeta.another
#print axioms JsProof.Test262.EvalMeta.retarget
#print axioms JsProof.Test262.EvalMeta.changed
#print axioms JsProof.Test262.EvalMeta.method_read
#print axioms JsProof.Test262.EvalMeta.super_pair
#print axioms JsProof.Test262.EvalMeta.permit
#print axioms JsProof.Test262.EvalMeta.SiteKind
#print axioms JsProof.Test262.EvalMeta.SiteKind.env
#print axioms JsProof.Test262.EvalMeta.Handler
#print axioms JsProof.Test262.EvalMeta.Attempt
#print axioms JsProof.Test262.EvalMeta.Attempt.call
#print axioms JsProof.Test262.EvalMeta.fault
#print axioms JsProof.Test262.EvalMeta.delivered
#print axioms JsProof.Test262.EvalMeta.blocked
#print axioms JsProof.Test262.EvalMeta.Blocked
#print axioms JsProof.Test262.EvalMeta.blocked_iff
#print axioms JsProof.Test262.EvalMeta.Blocked.early
#print axioms JsProof.Test262.EvalMeta.Blocked.preserved
#print axioms JsProof.Test262.EvalMeta.Blocked.caught
#print axioms JsProof.Test262.EvalMeta.reset
#print axioms JsProof.Test262.EvalMeta.two_errors
#print axioms JsProof.Test262.EvalMeta.Program
#print axioms JsProof.Test262.EvalMeta.lex
#print axioms JsProof.Test262.EvalMeta.Read.invoke
#print axioms JsProof.Test262.EvalMeta.Read.ordinary
#print axioms JsProof.Test262.EvalMeta.Read.callF
#print axioms JsProof.Test262.EvalMeta.Read.tryStart
#print axioms JsProof.Test262.EvalMeta.Read.catchEnd
#print axioms JsProof.Test262.EvalMeta.Read.note
#print axioms JsProof.Test262.EvalMeta.Read.assertions
#print axioms JsProof.Test262.EvalMeta.Read.twiceInside
#print axioms JsProof.Test262.EvalMeta.Read.top
#print axioms JsProof.Test262.EvalMeta.Read.arrowCall
#print axioms JsProof.Test262.EvalMeta.Read.ordinaryCall
#print axioms JsProof.Test262.EvalMeta.Read.caught
#print axioms JsProof.Test262.EvalMeta.Read.helper
#print axioms JsProof.Test262.EvalMeta.Read.flag
#print axioms JsProof.Test262.EvalMeta.Read.unchanged
#print axioms JsProof.Test262.EvalMeta.Read.executed
#print axioms JsProof.Test262.EvalMeta.Read.evaluatedArg
#print axioms JsProof.Test262.EvalMeta.Read.evaluated
#print axioms JsProof.Test262.EvalMeta.Read.target
#print axioms JsProof.Test262.EvalMeta.Read.member
#print axioms JsProof.Test262.EvalMeta.Read.prototype
#print axioms JsProof.Test262.EvalMeta.Read.script
#print axioms JsProof.Test262.EvalMeta.parse
#print axioms JsProof.Test262.EvalMeta.parse_iff
#print axioms JsProof.Test262.EvalMeta.check
#print axioms JsProof.Test262.EvalMeta.Effects
#print axioms JsProof.Test262.EvalMeta.check_iff
#print axioms JsProof.Test262.EvalMeta.Pass
#print axioms JsProof.Test262.EvalMeta.pass_both
#print axioms JsProof.Test262.EvalMeta.replay
#print axioms JsProof.Test262.EvalMeta.Pass.effects
#print axioms JsProof.Test262.EvalMeta.Tests.topExtends
#print axioms JsProof.Test262.EvalMeta.Tests.live
#print axioms JsProof.Test262.EvalMeta.Tests.wrongParent
#print axioms JsProof.Test262.EvalMeta.Tests.lineBeforeArrow
#print axioms JsProof.Test262.EvalMeta.Tests.trailingEffect
#print axioms JsProof.Test262.EvalMeta.Tests.constructIdentity
#print axioms JsProof.Test262.EvalMeta.Tests.unsupportedIsNotAnError
#print axioms JsProof.Test262.EvalMeta.Tests.ordinaryNewTargetIsValid
#print axioms JsProof.Test262.EvalMeta.Tests.missingMethodSemicolon
#print axioms JsProof.Test262.EvalMeta.Tests.methodAsi
#print axioms JsProof.Test262.EvalMeta.Tests.computedKeyWritesOnValidRead
#print axioms JsProof.Test262.EvalMeta.Tests.derivedCallOutOfScope
