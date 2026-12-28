import Test262StatementTrail
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.StatementTrail.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false


theorem escaped_ok :
    accepted .sloppy "this.let=5;\\u006cet/*split\n*/a;var a;" = true := by kernel_rfl
theorem empty_runs :
    accepted .both "; ;/*blank*/;;;;" = true := by kernel_rfl

theorem no_line :
    accepted .sloppy "this.let=5;l\\u0065t a;var a;" = false := by kernel_rfl
theorem ordinary_keyword :
    accepted .sloppy "this.let=5;let\na;var a;" = false := by kernel_rfl
theorem longer_name :
    accepted .sloppy "this.let=5;l\\u0065ts\na;var a;" = false := by kernel_rfl
theorem escape_in_keyword :
    accepted .sloppy "this.let=5;l\\u0065t\na;v\\u0061r a;" = false := by kernel_rfl
theorem wrong_profile :
    accepted .both "this.let=5;l\\u0065t\na;var a;" = false := by kernel_rfl
theorem debugger_skipped :
    accepted .both "while(/*always*/false) debugger;" = true := by kernel_rfl
theorem debug_not_skipped :
    accepted .both "while(true) debugger;" = false := by kernel_rfl
theorem trailing :
    accepted .both ";;;;a;" = false := by kernel_rfl
theorem none_present :
    accepted .both "/* ; */" = false := by kernel_rfl
theorem strict_preserved : (before true).getD Objects.Value.undef =
    GeneratorMeta.str "use strict" := rfl

end JsProof.Test262.StatementTrail.Tests

#print axioms JsProof.Test262.StatementTrail.blanks
#print axioms JsProof.Test262.StatementTrail.no_action
#print axioms JsProof.Test262.StatementTrail.retain
#print axioms JsProof.Test262.StatementTrail.loop
#print axioms JsProof.Test262.StatementTrail.skipped
#print axioms JsProof.Test262.StatementTrail.budget
#print axioms JsProof.Test262.StatementTrail.Op
#print axioms JsProof.Test262.StatementTrail.directive
#print axioms JsProof.Test262.StatementTrail.before
#print axioms JsProof.Test262.StatementTrail.empty_script
#print axioms JsProof.Test262.StatementTrail.skip_script
#print axioms JsProof.Test262.StatementTrail.global
#print axioms JsProof.Test262.StatementTrail.bind
#print axioms JsProof.Test262.StatementTrail.readBinding
#print axioms JsProof.Test262.StatementTrail.visible
#print axioms JsProof.Test262.StatementTrail.escaped
#print axioms JsProof.Test262.StatementTrail.escaped_changes
#print axioms JsProof.Test262.StatementTrail.marker
#print axioms JsProof.Test262.StatementTrail.name
#print axioms JsProof.Test262.StatementTrail.escaped_only
#print axioms JsProof.Test262.StatementTrail.piece
#print axioms JsProof.Test262.StatementTrail.scan
#print axioms JsProof.Test262.StatementTrail.lex
#print axioms JsProof.Test262.StatementTrail.Mode
#print axioms JsProof.Test262.StatementTrail.Program
#print axioms JsProof.Test262.StatementTrail.count
#print axioms JsProof.Test262.StatementTrail.only_empty
#print axioms JsProof.Test262.StatementTrail.read
#print axioms JsProof.Test262.StatementTrail.Observed
#print axioms JsProof.Test262.StatementTrail.check
#print axioms JsProof.Test262.StatementTrail.check_iff
#print axioms JsProof.Test262.StatementTrail.allowed
#print axioms JsProof.Test262.StatementTrail.Pass
#print axioms JsProof.Test262.StatementTrail.pass_both
#print axioms JsProof.Test262.StatementTrail.pass_sloppy
#print axioms JsProof.Test262.StatementTrail.replay
#print axioms JsProof.Test262.StatementTrail.no_strict_escape
#print axioms JsProof.Test262.StatementTrail.Tests.escaped_ok
#print axioms JsProof.Test262.StatementTrail.Tests.empty_runs
#print axioms JsProof.Test262.StatementTrail.Tests.no_line
#print axioms JsProof.Test262.StatementTrail.Tests.ordinary_keyword
#print axioms JsProof.Test262.StatementTrail.Tests.longer_name
#print axioms JsProof.Test262.StatementTrail.Tests.escape_in_keyword
#print axioms JsProof.Test262.StatementTrail.Tests.wrong_profile
#print axioms JsProof.Test262.StatementTrail.Tests.debugger_skipped
#print axioms JsProof.Test262.StatementTrail.Tests.debug_not_skipped
#print axioms JsProof.Test262.StatementTrail.Tests.trailing
#print axioms JsProof.Test262.StatementTrail.Tests.none_present
#print axioms JsProof.Test262.StatementTrail.Tests.strict_preserved
