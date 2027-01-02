import JSourceCallDiagnosticExecution
import JSourceCallPositionExamples

/-!
Examples use whole original expression strings. The second of two
identical zero-argument calls is refused by ID. In the nested case the
denied test is reached during evaluation of an ignored argument.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallDiagnostic
open CallTree (Tree Code)
open CallReader (Parsed)
open CallPosition
open CallOrder (atPath pathFor First)
open CallVisit (Probe Event Rule)
variable {source : String} {doc : Document} {q child : Code} {p : Pipe.Package}
  {path alt : List Nat} {args : List Code} {n i j : Nat}
  {x y : Flow.Val} {s : Flow.World} {a : Probe} {accepts : Rule} {cfg : Concrete.Input}

open CallVisit (withoutThird beforeReset)
def nested :=
  "(function(x){\"use strict\";return x;})(this,\n" ++
    "(function(x){'use strict';return x;})(" ++
    "(function(x){'use strict';for(;x;x=false){continue;}return x;})(this)))"

def duplicateIssue : Issue :=
  ⟨1,3,⟨[1],⟨78,79,115,116⟩,113,[]⟩,
    [⟨⟨[],⟨0,1,37,117⟩,35,[⟨38,77⟩,⟨78,117⟩]⟩,1⟩],.invoke⟩

def nestedIssue : Issue :=
  ⟨2,3,⟨[1,0],⟨82,83,145,150⟩,143,[⟨146,150⟩]⟩,
    [⟨⟨[],⟨0,1,37,152⟩,35,[⟨38,42⟩,⟨44,152⟩]⟩,1⟩,
     ⟨⟨[1],⟨44,45,81,151⟩,79,[⟨82,151⟩]⟩,0⟩],
    .test 0 true ⟨⟨108,113,115,116,117⟩,133,true⟩⟩

theorem duplicate_second :
    diagnose CallPosition.duplicate withoutThird = .denied duplicateIssue := by kernel_rfl

theorem duplicate_range :
    duplicateIssue.primary = ⟨78,117⟩ ∧ duplicateIssue.callee.function = ⟨79,114⟩ ∧
    duplicateIssue.callee.argumentList = ⟨115,117⟩ ∧ duplicateIssue.callee.actuals = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem ignored_nested : diagnose nested beforeReset = .denied nestedIssue := by kernel_rfl

theorem ignored_location :
    Refusal nested beforeReset nestedIssue ∧ nestedIssue.primary = ⟨113,114⟩ ∧
    nestedIssue.label = "Loop test after update denied" ∧
    nestedIssue.callers.map Parent.argument = [1,0] :=
  ⟨denied_iff.mp ignored_nested,rfl,rfl,rfl⟩

theorem nested_approved : diagnose nested (fun _ _ => true) = .approved receiver := by kernel_rfl

theorem initial_test :
    diagnose "(function(x){'use strict';x=false;for(;x;x=false){}return x;})()" beforeReset =
      .denied ⟨1,1,⟨[],⟨0,1,62,63⟩,60,[]⟩,[],.test 1 false ⟨⟨34,39,41,42,43⟩,50,false⟩⟩ := by
  kernel_rfl

theorem receiver_only :
    diagnose "this" (fun _ _ => false) = .approved receiver := by kernel_rfl

theorem outside_grammar :
    diagnose "(function(x){return x;})(this)" (fun _ _ => false) = .unsupported := by
  kernel_rfl

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.duplicate_second
#print axioms JsProof.JSCert.Source.CallDiagnostic.duplicate_range
#print axioms JsProof.JSCert.Source.CallDiagnostic.ignored_nested
#print axioms JsProof.JSCert.Source.CallDiagnostic.ignored_location
#print axioms JsProof.JSCert.Source.CallDiagnostic.nested_approved
#print axioms JsProof.JSCert.Source.CallDiagnostic.initial_test
#print axioms JsProof.JSCert.Source.CallDiagnostic.receiver_only
#print axioms JsProof.JSCert.Source.CallDiagnostic.outside_grammar
