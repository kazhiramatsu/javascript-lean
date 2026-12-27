import Test262AsyncNamedScope
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncNamedScope.Tests


def accepted (a s c : Bool) (body : String) : Bool :=
  match lexAll body with
  | .ok ts =>
    match parse ts with
    | some p => check a s c p
    | none => false
  | _ => false

def clientSource (site : String) : String :=
  "let callCount=0;let ref=async function* BindingIdentifier(){callCount++;" ++ site ++
  "return BindingIdentifier;};asyncTest(async()=>{let catchCount=0;try{" ++
  "(await(await ref()).next()).value}catch(error){catchCount++;" ++
  "assert(error instanceof TypeError);}assert.sameValue(catchCount,1);" ++
  "assert.sameValue(callCount,1);});"

def ordinary (site : String) : String :=
  "let callCount=0;let ref=function BindingIdentifier(){callCount++;" ++ site ++
  "return BindingIdentifier;};assert.sameValue(ref(),ref);assert.sameValue(callCount,1);"

theorem delayedError : accepted true true true (clientSource "eval('BindingIdentifier=1');") =
    true := by kernel_rfl

theorem innerArrow : accepted false false false (ordinary "(()=>{BindingIdentifier=1;})();") =
    true := by kernel_rfl

theorem strictModeMismatch :
    accepted false true false (ordinary "BindingIdentifier=1;") = false := by kernel_rfl

theorem harnessMismatch :
    accepted false true true (clientSource "eval('BindingIdentifier=1');") = false := by kernel_rfl

theorem noStringPermission :
    accepted true true false (clientSource "eval('BindingIdentifier=1');") = false := by kernel_rfl

theorem noUnusedPermission :
    accepted true true true (clientSource "BindingIdentifier=1;") = false := by kernel_rfl

theorem directEvalOnly :
    accepted true true true (clientSource "(0,eval)('BindingIdentifier=1');") = false := by kernel_rfl

theorem declarationInsideEval :
    accepted true true true (clientSource "eval('var BindingIdentifier=1');") =
    false := by kernel_rfl

theorem nestedScriptSuffix :
    accepted true true true (clientSource "eval('BindingIdentifier=1;ref()');") =
    false := by kernel_rfl

theorem arrowBreak :
    accepted false false false (ordinary "(()/*\n*/=>{BindingIdentifier=1;})();") =
    false := by kernel_rfl

theorem outerShadow :
    accepted false false false (ordinary "let BindingIdentifier=1;") = false := by kernel_rfl

theorem stopTwice :
    accepted true true false (clientSource "BindingIdentifier=1;" ++ "$DONE();") =
    false := by kernel_rfl

theorem retainsOutside :
    assign false Data.one (named .arrow .self [some ⟨.one,true,false⟩]) =
      some (.ignored,named .arrow .self [some ⟨.one,true,false⟩]) :=
  immutable false .arrow Data.self Data.one [some ⟨Data.one,true,false⟩]

theorem immediateOuter :
    run false ⟨true,false,.arrow,false⟩ = some [.enter,.returned,.checkCount,.done] :=
  run_iff.mpr ⟨rfl,rfl⟩

theorem actualCosts :
    jobs false false = 2 ∧ jobs false true = 2 ∧ jobs true true = 3 ∧ jobs true false = 4 :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncNamedScope.Tests

#print axioms JsProof.Test262.AsyncNamedScope.Cell
#print axioms JsProof.Test262.AsyncNamedScope.Environment
#print axioms JsProof.Test262.AsyncNamedScope.get
#print axioms JsProof.Test262.AsyncNamedScope.Effect
#print axioms JsProof.Test262.AsyncNamedScope.assign
#print axioms JsProof.Test262.AsyncNamedScope.Site
#print axioms JsProof.Test262.AsyncNamedScope.descend
#print axioms JsProof.Test262.AsyncNamedScope.named
#print axioms JsProof.Test262.AsyncNamedScope.expected
#print axioms JsProof.Test262.AsyncNamedScope.get_name
#print axioms JsProof.Test262.AsyncNamedScope.immutable
#print axioms JsProof.Test262.AsyncNamedScope.strict_binding
#print axioms JsProof.Test262.AsyncNamedScope.writable
#print axioms JsProof.Test262.AsyncNamedScope.Exit
#print axioms JsProof.Test262.AsyncNamedScope.invoke
#print axioms JsProof.Test262.AsyncNamedScope.invoke_exact
#print axioms JsProof.Test262.AsyncNamedScope.Data
#print axioms JsProof.Test262.AsyncNamedScope.Report
#print axioms JsProof.Test262.AsyncNamedScope.perform
#print axioms JsProof.Test262.AsyncNamedScope.perform_eq
#print axioms JsProof.Test262.AsyncNamedScope.Program
#print axioms JsProof.Test262.AsyncNamedScope.Tag
#print axioms JsProof.Test262.AsyncNamedScope.World
#print axioms JsProof.Test262.AsyncNamedScope.Event
#print axioms JsProof.Test262.AsyncNamedScope.Machine
#print axioms JsProof.Test262.AsyncNamedScope.self
#print axioms JsProof.Test262.AsyncNamedScope.error
#print axioms JsProof.Test262.AsyncNamedScope.generatorObject
#print axioms JsProof.Test262.AsyncNamedScope.resultObject
#print axioms JsProof.Test262.AsyncNamedScope.undef
#print axioms JsProof.Test262.AsyncNamedScope.outcome
#print axioms JsProof.Test262.AsyncNamedScope.compare
#print axioms JsProof.Test262.AsyncNamedScope.prepare
#print axioms JsProof.Test262.AsyncNamedScope.advance
#print axioms JsProof.Test262.AsyncNamedScope.reply
#print axioms JsProof.Test262.AsyncNamedScope.step
#print axioms JsProof.Test262.AsyncNamedScope.trace
#print axioms JsProof.Test262.AsyncNamedScope.jobs
#print axioms JsProof.Test262.AsyncNamedScope.execute
#print axioms JsProof.Test262.AsyncNamedScope.run
#print axioms JsProof.Test262.AsyncNamedScope.Quiescent
#print axioms JsProof.Test262.AsyncNamedScope.Execution
#print axioms JsProof.Test262.AsyncNamedScope.Execution.complete
#print axioms JsProof.Test262.AsyncNamedScope.Execution.no_unhandled
#print axioms JsProof.Test262.AsyncNamedScope.stopped
#print axioms JsProof.Test262.AsyncNamedScope.trace_iff
#print axioms JsProof.Test262.AsyncNamedScope.Execution.unique_cost
#print axioms JsProof.Test262.AsyncNamedScope.expectedEvents
#print axioms JsProof.Test262.AsyncNamedScope.exact_events
#print axioms JsProof.Test262.AsyncNamedScope.run_iff
#print axioms JsProof.Test262.AsyncNamedScope.launch_events
#print axioms JsProof.Test262.AsyncNamedScope.async_exact
#print axioms JsProof.Test262.AsyncNamedScope.return_cost
#print axioms JsProof.Test262.AsyncNamedScope.Tokens
#print axioms JsProof.Test262.AsyncNamedScope.lexAll
#print axioms JsProof.Test262.AsyncNamedScope.asynchronous
#print axioms JsProof.Test262.AsyncNamedScope.generator
#print axioms JsProof.Test262.AsyncNamedScope.increment
#print axioms JsProof.Test262.AsyncNamedScope.assignment
#print axioms JsProof.Test262.AsyncNamedScope.evalBody
#print axioms JsProof.Test262.AsyncNamedScope.store
#print axioms JsProof.Test262.AsyncNamedScope.definition
#print axioms JsProof.Test262.AsyncNamedScope.asyncStart
#print axioms JsProof.Test262.AsyncNamedScope.refCall
#print axioms JsProof.Test262.AsyncNamedScope.nextCall
#print axioms JsProof.Test262.AsyncNamedScope.client
#print axioms JsProof.Test262.AsyncNamedScope.same
#print axioms JsProof.Test262.AsyncNamedScope.count
#print axioms JsProof.Test262.AsyncNamedScope.asyncError
#print axioms JsProof.Test262.AsyncNamedScope.syncError
#print axioms JsProof.Test262.AsyncNamedScope.observation
#print axioms JsProof.Test262.AsyncNamedScope.parse
#print axioms JsProof.Test262.AsyncNamedScope.needsEval
#print axioms JsProof.Test262.AsyncNamedScope.check
#print axioms JsProof.Test262.AsyncNamedScope.Pass
#print axioms JsProof.Test262.AsyncNamedScope.checked
#print axioms JsProof.Test262.AsyncNamedScope.pass
#print axioms JsProof.Test262.AsyncNamedScope.Pass.replay
#print axioms JsProof.Test262.AsyncNamedScope.Pass.async_execution
#print axioms JsProof.Test262.AsyncNamedScope.Tests.delayedError
#print axioms JsProof.Test262.AsyncNamedScope.Tests.innerArrow
#print axioms JsProof.Test262.AsyncNamedScope.Tests.strictModeMismatch
#print axioms JsProof.Test262.AsyncNamedScope.Tests.harnessMismatch
#print axioms JsProof.Test262.AsyncNamedScope.Tests.noStringPermission
#print axioms JsProof.Test262.AsyncNamedScope.Tests.noUnusedPermission
#print axioms JsProof.Test262.AsyncNamedScope.Tests.directEvalOnly
#print axioms JsProof.Test262.AsyncNamedScope.Tests.declarationInsideEval
#print axioms JsProof.Test262.AsyncNamedScope.Tests.nestedScriptSuffix
#print axioms JsProof.Test262.AsyncNamedScope.Tests.arrowBreak
#print axioms JsProof.Test262.AsyncNamedScope.Tests.outerShadow
#print axioms JsProof.Test262.AsyncNamedScope.Tests.stopTwice
#print axioms JsProof.Test262.AsyncNamedScope.Tests.retainsOutside
#print axioms JsProof.Test262.AsyncNamedScope.Tests.immediateOuter
#print axioms JsProof.Test262.AsyncNamedScope.Tests.actualCosts
