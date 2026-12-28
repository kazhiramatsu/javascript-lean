import Test262ReferenceCounter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ReferenceCounter.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def snippet (post : String) (second : String) (target : String) : String :=
  "var count=0;var knock=function(){count" ++ post ++ "};knock();" ++
  "if(count!==1){throw new Test262Error('a'+(count));}" ++
  "this['" ++ target ++ "']();if(count!==" ++ second ++ "){throw new Test262Error('b'+(count));}"

theorem shared : test (snippet "++" "2" "knock") = true := by kernel_rfl
theorem no_postfix : test (snippet "\n++" "2" "knock") = false := by kernel_rfl
theorem failed_second : test (snippet "++" "1" "knock") = false := by kernel_rfl

theorem extra : test (snippet "++" "2" "other") = false := by kernel_rfl
theorem blocked_comment : test (snippet "/*\n*/++" "2" "knock") = false := by kernel_rfl
theorem no_tail : test (snippet "++" "2" "knock" ++ "count++;") = false := by kernel_rfl

def localCheck (expected : String) : String :=
  "var n=1; var m=n; function addFirst2Second(first,second){first+=second;}" ++
  "addFirst2Second(n,m); if(m!==" ++ expected ++ "){throw new Test262Error('m'+(m));}"

theorem retained : test (localCheck "1") = true := by kernel_rfl
theorem fresh_parameter : test (localCheck "2") = false := by kernel_rfl

theorem bare : self true .declared false = .undef := rfl
theorem dotted : self true .literal false = .object 4 := rfl
theorem bound : self true .declared true = .object 0 := rfl
theorem fromGlobal : self false .assigned false = .object 0 := rfl


end JsProof.Test262.ReferenceCounter.Tests

#print axioms JsProof.Test262.ReferenceCounter.doubled
#print axioms JsProof.Test262.ReferenceCounter.add
#print axioms JsProof.Test262.ReferenceCounter.add_eq
#print axioms JsProof.Test262.ReferenceCounter.adjust_eq
#print axioms JsProof.Test262.ReferenceCounter.actions
#print axioms JsProof.Test262.ReferenceCounter.increment
#print axioms JsProof.Test262.ReferenceCounter.increment_iff
#print axioms JsProof.Test262.ReferenceCounter.parameters
#print axioms JsProof.Test262.ReferenceCounter.passed_by_value
#print axioms JsProof.Test262.ReferenceCounter.rejectBox
#print axioms JsProof.Test262.ReferenceCounter.receivers
#print axioms JsProof.Test262.ReferenceCounter.Site
#print axioms JsProof.Test262.ReferenceCounter.Site.counter
#print axioms JsProof.Test262.ReferenceCounter.Site.owner
#print axioms JsProof.Test262.ReferenceCounter.Site.method
#print axioms JsProof.Test262.ReferenceCounter.Site.inferred
#print axioms JsProof.Test262.ReferenceCounter.Site.declarations
#print axioms JsProof.Test262.ReferenceCounter.Program
#print axioms JsProof.Test262.ReferenceCounter.Closure
#print axioms JsProof.Test262.ReferenceCounter.Closure.object
#print axioms JsProof.Test262.ReferenceCounter.create
#print axioms JsProof.Test262.ReferenceCounter.prepare
#print axioms JsProof.Test262.ReferenceCounter.target
#print axioms JsProof.Test262.ReferenceCounter.Target
#print axioms JsProof.Test262.ReferenceCounter.target_iff
#print axioms JsProof.Test262.ReferenceCounter.invoke
#print axioms JsProof.Test262.ReferenceCounter.Invoked
#print axioms JsProof.Test262.ReferenceCounter.invoke_iff
#print axioms JsProof.Test262.ReferenceCounter.closure
#print axioms JsProof.Test262.ReferenceCounter.snapshot
#print axioms JsProof.Test262.ReferenceCounter.self
#print axioms JsProof.Test262.ReferenceCounter.initialized
#print axioms JsProof.Test262.ReferenceCounter.observed
#print axioms JsProof.Test262.ReferenceCounter.calls
#print axioms JsProof.Test262.ReferenceCounter.deterministic
#print axioms JsProof.Test262.ReferenceCounter.fname
#print axioms JsProof.Test262.ReferenceCounter.firstFrame
#print axioms JsProof.Test262.ReferenceCounter.after
#print axioms JsProof.Test262.ReferenceCounter.initLocals
#print axioms JsProof.Test262.ReferenceCounter.applyLocals
#print axioms JsProof.Test262.ReferenceCounter.finalFrame
#print axioms JsProof.Test262.ReferenceCounter.local_effect
#print axioms JsProof.Test262.ReferenceCounter.Observed
#print axioms JsProof.Test262.ReferenceCounter.observed_iff
#print axioms JsProof.Test262.ReferenceCounter.Runs
#print axioms JsProof.Test262.ReferenceCounter.check
#print axioms JsProof.Test262.ReferenceCounter.check_iff
#print axioms JsProof.Test262.ReferenceCounter.Tokens
#print axioms JsProof.Test262.ReferenceCounter.lex
#print axioms JsProof.Test262.ReferenceCounter.Read.init
#print axioms JsProof.Test262.ReferenceCounter.Read.observe
#print axioms JsProof.Test262.ReferenceCounter.Read.counter
#print axioms JsProof.Test262.ReferenceCounter.Read.params
#print axioms JsProof.Test262.ReferenceCounter.Read.script
#print axioms JsProof.Test262.ReferenceCounter.parse
#print axioms JsProof.Test262.ReferenceCounter.parse_iff
#print axioms JsProof.Test262.ReferenceCounter.Pass
#print axioms JsProof.Test262.ReferenceCounter.pass_both
#print axioms JsProof.Test262.ReferenceCounter.replay
#print axioms JsProof.Test262.ReferenceCounter.Tests.shared
#print axioms JsProof.Test262.ReferenceCounter.Tests.no_postfix
#print axioms JsProof.Test262.ReferenceCounter.Tests.failed_second
#print axioms JsProof.Test262.ReferenceCounter.Tests.extra
#print axioms JsProof.Test262.ReferenceCounter.Tests.blocked_comment
#print axioms JsProof.Test262.ReferenceCounter.Tests.no_tail
#print axioms JsProof.Test262.ReferenceCounter.Tests.retained
#print axioms JsProof.Test262.ReferenceCounter.Tests.fresh_parameter
#print axioms JsProof.Test262.ReferenceCounter.Tests.bare
#print axioms JsProof.Test262.ReferenceCounter.Tests.dotted
#print axioms JsProof.Test262.ReferenceCounter.Tests.bound
#print axioms JsProof.Test262.ReferenceCounter.Tests.fromGlobal
