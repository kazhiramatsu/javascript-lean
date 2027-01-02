import JSourceCallReport
import JSourceCallDiagnosticExamples

/-!
Two identical zero-argument calls, a denied second check inside
an ignored argument, and a multi-line call with a tab and both kinds
of CR line endings. These exercise the named policy interface.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReport
open CallTree (Tree Code)
open CallReader (Parsed)
open CallPosition CallDiagnostic
open CallOrder (atPath pathFor First)
open CallVisit (Probe Event Rule)
variable {source : String} {doc : Document} {q child : Code} {p : Pipe.Package}
  {path alt : List Nat} {args : List Code} {n i j : Nat}
  {x y : Flow.Val} {s : Flow.World} {a : Probe} {accepts : Rule} {cfg : Concrete.Input}
variable {f g : CallDiagnostic.Frame} {r : Issue} {chain : List Parent} {d : Detail}

def windows := " \r\n\t(function(x){\"use strict\";\rreturn x;})(this)"

theorem duplicate_byte :
    (runPolicy CallPosition.duplicate "withoutThird").positions.head? =
      some ⟨⟨[1],"Function call denied",⟨78,117⟩⟩,⟨1,79⟩,⟨1,118⟩⟩ := by
  rw [selected (show policy "withoutThird" = some CallVisit.withoutThird from rfl),
    report,duplicate_second]
  exact rows_head _ _

theorem ignored_byte :
    (runPolicy nested "beforeReset").positions.head? =
      some ⟨⟨[1,0],"Loop test after update denied",⟨113,114⟩⟩,⟨2,70⟩,⟨2,71⟩⟩ := by
  rw [selected (show policy "beforeReset" = some CallVisit.beforeReset from rfl),
    report,ignored_nested]
  exact rows_head _ _

theorem one_character : (preview nested nestedIssue.primary).selected = ['x'] := by
  kernel_rfl

theorem supported :
    showPolicy nested "allow" = "All requests permitted. The expression returns globalThis." := by
  rw [showPolicy,selected (show policy "allow" = some (fun _ _ => true) from rfl),
    report,nested_approved]
  rfl

theorem tabbed :
    showPolicy windows "deny" =
      "Function call denied at 2:2–3:18  bytes [4,48)\n" ++
      "Request 1 in execution order, call 1 in source order\n" ++
      "Argument path   root\n" ++
      "2 |     (function(x){\"use strict\";\n" ++
      "  |     ~~~~~~~~~~~~~~~~~~~~~~~~~~\n" ++
      "Locations (line:byte-column, exclusive ends)\n" ++
      "  root   Function expression   2:3–3:11  bytes [5,41)\n" ++
      "  root   Argument list   3:12–3:18  bytes [42,48)\n" ++
      "  root   Argument 1   3:13–3:17  bytes [43,47)" := by
  kernel_rfl

theorem no_location :
    (runPolicy "(function(x){return x;})(this)" "deny").positions = [] ∧
    (runPolicy nested "unknown").positions = [] := by
  constructor
  · rw [selected (show policy "deny" = some (fun _ _ => false) from rfl),report,outside_grammar]
  · exact (unknown_policy (name := "unknown") rfl).2

end JsProof.JSCert.Source.CallReport

#print axioms JsProof.JSCert.Source.CallReport.duplicate_byte
#print axioms JsProof.JSCert.Source.CallReport.ignored_byte
#print axioms JsProof.JSCert.Source.CallReport.one_character
#print axioms JsProof.JSCert.Source.CallReport.supported
#print axioms JsProof.JSCert.Source.CallReport.tabbed
#print axioms JsProof.JSCert.Source.CallReport.no_location
