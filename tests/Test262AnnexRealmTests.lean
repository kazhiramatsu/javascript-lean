import Test262AnnexRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexRealm.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def scenario (scriptArg result : String) :=
  "eval('if (true) { function test262Fn() { } }');" ++
    "$262.evalScript(" ++ scriptArg ++ ");assert.sameValue(test262Fn," ++ result ++ ");"

theorem strings : accepted (scenario "\"let test\"+\"262Fn='v';\"" "'v'") = true := by kernel_rfl
theorem mismatched : accepted (scenario "'let test262Fn=19;'" "20") = false := by kernel_rfl
theorem same_scope : accepted (scenario "'var test262Fn = 1;'" "1") = false := by kernel_rfl
theorem different_name : accepted (scenario "'let test262 = 1;'" "1") = false := by kernel_rfl
theorem inner_tail : accepted (scenario "'let test262Fn=1; test262Fn++;'" "1") = false := by kernel_rfl
theorem repeated (v w) :
    evaluate (boundGlobal initial v) w = some .syntax :=
  (transfer true v).once w
theorem tdz : resolve (reserveGlobal (prior false)) = some .beforeInit := rfl
theorem nonconfigurable (x) : evaluate
    {visible := {properties := [(name,.data .undef true true false)]}} x = some .syntax := rfl
theorem strict_absent : resolve (prior true) = some .missing := rfl
theorem sloppy_global : resolve (prior false) = some (.found functionValue) := rfl

end JsProof.Test262.AnnexRealm.Tests

#print axioms JsProof.Test262.AnnexRealm.name
#print axioms JsProof.Test262.AnnexRealm.lexicalSite
#print axioms JsProof.Test262.AnnexRealm.blockSite
#print axioms JsProof.Test262.AnnexRealm.Env
#print axioms JsProof.Test262.AnnexRealm.restricted
#print axioms JsProof.Test262.AnnexRealm.restricted_iff
#print axioms JsProof.Test262.AnnexRealm.Answer
#print axioms JsProof.Test262.AnnexRealm.resolve
#print axioms JsProof.Test262.AnnexRealm.canDeclare
#print axioms JsProof.Test262.AnnexRealm.reserveGlobal
#print axioms JsProof.Test262.AnnexRealm.boundGlobal
#print axioms JsProof.Test262.AnnexRealm.Completion
#print axioms JsProof.Test262.AnnexRealm.evaluate
#print axioms JsProof.Test262.AnnexRealm.reserved
#print axioms JsProof.Test262.AnnexRealm.shadowed
#print axioms JsProof.Test262.AnnexRealm.execute
#print axioms JsProof.Test262.AnnexRealm.allowed
#print axioms JsProof.Test262.AnnexRealm.blocked
#print axioms JsProof.Test262.AnnexRealm.initial
#print axioms JsProof.Test262.AnnexRealm.created
#print axioms JsProof.Test262.AnnexRealm.functionValue
#print axioms JsProof.Test262.AnnexRealm.block
#print axioms JsProof.Test262.AnnexRealm.setup
#print axioms JsProof.Test262.AnnexRealm.prior
#print axioms JsProof.Test262.AnnexRealm.ordinary
#print axioms JsProof.Test262.AnnexRealm.first
#print axioms JsProof.Test262.AnnexRealm.hostScript
#print axioms JsProof.Test262.AnnexRealm.host_iff
#print axioms JsProof.Test262.AnnexRealm.run
#print axioms JsProof.Test262.AnnexRealm.transferred
#print axioms JsProof.Test262.AnnexRealm.Transfer
#print axioms JsProof.Test262.AnnexRealm.transfer
#print axioms JsProof.Test262.AnnexRealm.direct
#print axioms JsProof.Test262.AnnexRealm.subsequent
#print axioms JsProof.Test262.AnnexRealm.Source
#print axioms JsProof.Test262.AnnexRealm.source
#print axioms JsProof.Test262.AnnexRealm.Program
#print axioms JsProof.Test262.AnnexRealm.parse
#print axioms JsProof.Test262.AnnexRealm.Linked
#print axioms JsProof.Test262.AnnexRealm.linked
#print axioms JsProof.Test262.AnnexRealm.check
#print axioms JsProof.Test262.AnnexRealm.Observed
#print axioms JsProof.Test262.AnnexRealm.check_iff
#print axioms JsProof.Test262.AnnexRealm.lex
#print axioms JsProof.Test262.AnnexRealm.Pass
#print axioms JsProof.Test262.AnnexRealm.pass_both
#print axioms JsProof.Test262.AnnexRealm.replay
#print axioms JsProof.Test262.AnnexRealm.Pass.arguments
#print axioms JsProof.Test262.AnnexRealm.Tests.strings
#print axioms JsProof.Test262.AnnexRealm.Tests.mismatched
#print axioms JsProof.Test262.AnnexRealm.Tests.same_scope
#print axioms JsProof.Test262.AnnexRealm.Tests.different_name
#print axioms JsProof.Test262.AnnexRealm.Tests.inner_tail
#print axioms JsProof.Test262.AnnexRealm.Tests.repeated
#print axioms JsProof.Test262.AnnexRealm.Tests.tdz
#print axioms JsProof.Test262.AnnexRealm.Tests.nonconfigurable
#print axioms JsProof.Test262.AnnexRealm.Tests.strict_absent
#print axioms JsProof.Test262.AnnexRealm.Tests.sloppy_global
