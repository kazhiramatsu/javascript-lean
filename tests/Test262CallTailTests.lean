import Test262CallTail
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CallTail.Tests

def parseScript (s : String) : Option Program :=
  match lex s with
  | .error _ => none
  | .ok ts => parse ts

def simple (op body : String) :=
  "var callCount=0;(function f(n){if(n===0){callCount+=1" ++ op ++ "return;}return" ++
    body ++ "(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);"

def alias (directive binding : String) :=
  "var callCount=0;(function(){function f(n){" ++ directive ++
    ";if(n===0){callCount+=1;return;}return eval(n-1);}" ++ binding ++
    "f($MAX_ITERATIONS);})();assert.sameValue(callCount,1);"

def scopedBody (endTokens : String) :=
  "var callCount=0;var f,scope={};with(scope){f=function(n){'use strict';" ++
    "if(n===0){callCount+=1;return;}return eval(n-1);}" ++ endTokens ++
    "scope.eval=f;f($MAX_ITERATIONS);assert.sameValue(callCount,1);"

theorem beforeBrace : parseScript (scopedBody "}") = some .viaWith := by kernel_rfl

theorem explicitTerminator : parseScript (scopedBody ";}") = some .viaWith := by kernel_rfl

theorem absentWithBrace : parseScript (scopedBody "\n") = none := by kernel_rfl

theorem extraAssignment : parseScript (scopedBody ";f=eval;}") = none := by kernel_rfl

theorem named : parseScript (simple "\n" " f") = some .self := by kernel_rfl

theorem aliased : parseScript (alias "\"use strict\"" "eval(\"var eval = f;\");") =
    some .dynamic := by kernel_rfl

theorem escapedDirective :
    parseScript (alias "\"use\\x20strict\"" "var eval=f;") = none := by kernel_rfl

theorem increased : parseScript (simple ";" " f" ++ "callCount++;") = none := by kernel_rfl

theorem missingBreak : parseScript (simple " " " f") = none := by kernel_rfl

theorem restrictedReturn : parseScript (simple ";" "/*\n*/f") = none := by kernel_rfl

theorem differentAlias :
    parseScript (alias "'use strict'" "eval(\"var eval = g;\");") = none := by kernel_rfl

theorem innerDirective : succeeds true .dynamic = false := rfl

theorem inherited : succeeds false .factory = false := rfl

theorem wrongCount :
    TemplateTail.helper "var $MAX_ITERATIONS=99999;" = some 99999 := by kernel_rfl

theorem rejected {strict src} :
    ¬Pass strict "var $MAX_ITERATIONS=99999;" src :=
  fun ok => (by decide : (99999 : Nat) ≠ TemplateTail.count) (ok.fixed wrongCount)

theorem withReceiver :
    select .viaWith (current .viaWith [] .undef 2) =
      some (⟨fn,.object 1⟩,publish .viaWith) := selected _ _ _ _

theorem runs (p ks) :
    execute p 100000 ks 100001 = some (.undef,ks) ∧ execute p 100000 ks 100000 = none :=
  ⟨(arbitrary p ks (by decide : 100000 ≤ TemplateTail.limit)).budget 100001,
    (arbitrary p ks (by decide : 100000 ≤ TemplateTail.limit)).budget 100000⟩


end JsProof.Test262.CallTail.Tests

#print axioms JsProof.Test262.CallTail.Program
#print axioms JsProof.Test262.CallTail.Program.strictScript
#print axioms JsProof.Test262.CallTail.Program.alias
#print axioms JsProof.Test262.CallTail.Program.locals
#print axioms JsProof.Test262.CallTail.Program.receiver
#print axioms JsProof.Test262.CallTail.Program.chain
#print axioms JsProof.Test262.CallTail.Program.owner
#print axioms JsProof.Test262.CallTail.Program.name
#print axioms JsProof.Test262.CallTail.Program.lexical
#print axioms JsProof.Test262.CallTail.Program.lexicals
#print axioms JsProof.Test262.CallTail.fn
#print axioms JsProof.Test262.CallTail.intrinsic
#print axioms JsProof.Test262.CallTail.initial
#print axioms JsProof.Test262.CallTail.capture
#print axioms JsProof.Test262.CallTail.publish
#print axioms JsProof.Test262.CallTail.ctx
#print axioms JsProof.Test262.CallTail.throughWith
#print axioms JsProof.Test262.CallTail.globalWrite
#print axioms JsProof.Test262.CallTail.localWrites
#print axioms JsProof.Test262.CallTail.instantiate
#print axioms JsProof.Test262.CallTail.initialized
#print axioms JsProof.Test262.CallTail.getFunction
#print axioms JsProof.Test262.CallTail.lookup
#print axioms JsProof.Test262.CallTail.direct
#print axioms JsProof.Test262.CallTail.different
#print axioms JsProof.Test262.CallTail.Position
#print axioms JsProof.Test262.CallTail.tail
#print axioms JsProof.Test262.CallTail.positions
#print axioms JsProof.Test262.CallTail.Program.lookupKind
#print axioms JsProof.Test262.CallTail.Program.peak
#print axioms JsProof.Test262.CallTail.release
#print axioms JsProof.Test262.CallTail.schedule
#print axioms JsProof.Test262.CallTail.freed
#print axioms JsProof.Test262.CallTail.bounded
#print axioms JsProof.Test262.CallTail.localClosure
#print axioms JsProof.Test262.CallTail.names
#print axioms JsProof.Test262.CallTail.Context
#print axioms JsProof.Test262.CallTail.activate
#print axioms JsProof.Test262.CallTail.current
#print axioms JsProof.Test262.CallTail.factory
#print axioms JsProof.Test262.CallTail.select
#print axioms JsProof.Test262.CallTail.boundNames
#print axioms JsProof.Test262.CallTail.selected
#print axioms JsProof.Test262.CallTail.directEval
#print axioms JsProof.Test262.CallTail.ordinary
#print axioms JsProof.Test262.CallTail.transfer
#print axioms JsProof.Test262.CallTail.moved
#print axioms JsProof.Test262.CallTail.Stop
#print axioms JsProof.Test262.CallTail.Result
#print axioms JsProof.Test262.CallTail.base
#print axioms JsProof.Test262.CallTail.step
#print axioms JsProof.Test262.CallTail.after
#print axioms JsProof.Test262.CallTail.last
#print axioms JsProof.Test262.CallTail.initialCount
#print axioms JsProof.Test262.CallTail.countOnce
#print axioms JsProof.Test262.CallTail.finalCount
#print axioms JsProof.Test262.CallTail.increment
#print axioms JsProof.Test262.CallTail.terminal
#print axioms JsProof.Test262.CallTail.done
#print axioms JsProof.Test262.CallTail.again
#print axioms JsProof.Test262.CallTail.Transfer
#print axioms JsProof.Test262.CallTail.proper
#print axioms JsProof.Test262.CallTail.Transfer.preserved
#print axioms JsProof.Test262.CallTail.Trace
#print axioms JsProof.Test262.CallTail.run
#print axioms JsProof.Test262.CallTail.Trace.exact
#print axioms JsProof.Test262.CallTail.Trace.unique
#print axioms JsProof.Test262.CallTail.Bounded
#print axioms JsProof.Test262.CallTail.all_inputs
#print axioms JsProof.Test262.CallTail.callers
#print axioms JsProof.Test262.CallTail.first
#print axioms JsProof.Test262.CallTail.initialCall
#print axioms JsProof.Test262.CallTail.entry
#print axioms JsProof.Test262.CallTail.begin
#print axioms JsProof.Test262.CallTail.started
#print axioms JsProof.Test262.CallTail.resume
#print axioms JsProof.Test262.CallTail.finalState
#print axioms JsProof.Test262.CallTail.resumed
#print axioms JsProof.Test262.CallTail.execute
#print axioms JsProof.Test262.CallTail.Execution
#print axioms JsProof.Test262.CallTail.arbitrary
#print axioms JsProof.Test262.CallTail.Execution.budget
#print axioms JsProof.Test262.CallTail.lex
#print axioms JsProof.Test262.CallTail.lexical
#print axioms JsProof.Test262.CallTail.Read.testZero
#print axioms JsProof.Test262.CallTail.Read.args
#print axioms JsProof.Test262.CallTail.Read.target
#print axioms JsProof.Test262.CallTail.Read.strictBody
#print axioms JsProof.Test262.CallTail.Read.invoke
#print axioms JsProof.Test262.CallTail.Read.assignment
#print axioms JsProof.Test262.CallTail.Read.setup
#print axioms JsProof.Test262.CallTail.Read.main
#print axioms JsProof.Test262.CallTail.Read.script
#print axioms JsProof.Test262.CallTail.parse
#print axioms JsProof.Test262.CallTail.parse_iff
#print axioms JsProof.Test262.CallTail.inner
#print axioms JsProof.Test262.CallTail.installAlias
#print axioms JsProof.Test262.CallTail.setup
#print axioms JsProof.Test262.CallTail.prepared
#print axioms JsProof.Test262.CallTail.succeeds
#print axioms JsProof.Test262.CallTail.Pass
#print axioms JsProof.Test262.CallTail.pass
#print axioms JsProof.Test262.CallTail.replay
#print axioms JsProof.Test262.CallTail.Pass.result
#print axioms JsProof.Test262.CallTail.Pass.fixed
#print axioms JsProof.Test262.CallTail.Tests.named
#print axioms JsProof.Test262.CallTail.Tests.aliased
#print axioms JsProof.Test262.CallTail.Tests.escapedDirective
#print axioms JsProof.Test262.CallTail.Tests.increased
#print axioms JsProof.Test262.CallTail.Tests.missingBreak
#print axioms JsProof.Test262.CallTail.Tests.restrictedReturn
#print axioms JsProof.Test262.CallTail.Tests.differentAlias
#print axioms JsProof.Test262.CallTail.Tests.innerDirective
#print axioms JsProof.Test262.CallTail.Tests.inherited
#print axioms JsProof.Test262.CallTail.Tests.wrongCount
#print axioms JsProof.Test262.CallTail.Tests.rejected
#print axioms JsProof.Test262.CallTail.Tests.withReceiver
#print axioms JsProof.Test262.CallTail.Tests.runs

#print axioms JsProof.Test262.CallTail.Tests.beforeBrace
#print axioms JsProof.Test262.CallTail.Tests.explicitTerminator
#print axioms JsProof.Test262.CallTail.Tests.absentWithBrace
#print axioms JsProof.Test262.CallTail.Tests.extraAssignment
